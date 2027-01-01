// Compiled in a temporary copy of fixtures by interop.test.mjs. Generate only
// the signed snapshots needed to test the driver. This is not an app or a save
// implementation. There is no device storage, pairing ceremony or activity log.
package fixtures

import (
	"encoding/json"
	"fmt"
	"os"
	"testing"
)

func TestReplay(t *testing.T) {
	var q struct {
		N                 int
		Password, Updated string
		Value             []byte
	}

	if err := json.NewDecoder(os.Stdin).Decode(&q); err != nil {
		t.Fatal(err)
	}
	vault, reg, locker, zero := fake("vault", 32), fake("reg", 32), fake("locker", 32), make(b, 32)
	first, second := fake("first", 32), fake("second", 32)
	owner, membership, recovery := newDevice("owner"), newDevice("membership"), newDevice("recovery")
	roles := a{a{1, approver(owner)}, a{2, approver(membership)}}
	names := []string{"A1", "B1", "C1", "B2", "A2", "C2"}
	devs := []device{}
	for _, name := range names {
		devs = append(devs, newDevice(name))
	}
	old := m{1: fake("ownerID", 32), 2: vault, 5: reg, 6: 0, 7: 0, 8: a{1}, 9: hash("root", cat(vault, first)), 10: approver(recovery), 11: a{}, 12: a{devs[0].id}, 13: a{}, 14: a{1, a{fake("p", 32)}}, 15: false, 16: 1, 17: roles}
	var previous, entryBytes b
	root := first
	members := 1
	for n := 1; n <= q.N; n++ {
		nn := uint64(n)
		signer := devs[[]int{0, 0, 0, 0, 1, 0, 2, 3, 3, 3}[n]]
		if n == 6 && os.Getenv("INTEROP_FAULT") == "signer" {
			signer = devs[0]
		}
		c := change{signer: signer}
		next := with(old, m{3: n})
		if n == 1 {
			next[6] = 1
		}
		target := map[int]int{3: 1, 5: 2, 8: 4, 9: 5}[n]
		if target != 0 {
			members++
			d := devs[target]
			next[12] = sorted(append(append(a{}, old[12].(a)...), d.id))
			c.plan = m{2: 3, 3: a{signer.id, d.id}}
			c.approvals = []approval{{"plan/owner", owner, false}, {"plan/membership", membership, false}, {"plan/joining", d, true}}
		}
		if n == 7 {
			members++
			root = second
			next[7] = 1
			next[9] = hash("root", cat(vault, root))
			next[10] = approver(newDevice("newrecovery"))
			next[11] = sorted(a{old[9], old[10]})
			next[12] = a{signer.id}
			next[13] = old[12]
			c.plan = m{2: 7, 3: a{signer.id, next[9], next[10], roles}}
			c.approvals = []approval{{"plan/recovery", recovery, false}}
			c.before = first
		}
		link := func(kind byte, name string, body m) a {
			return a{put(box(kind, kdf(root, name, vault, 32), vault, zero, nn, enc(body))), nn}
		}
		people := a{}
		for i := 0; i < members; i++ {
			d := devs[i]
			people = append(people, m{1: d.id, 2: names[i], 3: d.spk, 4: d.kpk, 5: 1})
		}
		k := link(control, "control", m{1: sorted(people), 2: a{}, 3: a{}, 4: a{}, 5: a{}, 6: a{}, 7: a{}, 8: a{}, 9: 1})
		f := link(folders, "folders", m{1: a{}})
		entries := a{}
		lk := kdf(root, "locker", cat(vault, locker), 32)
		add := func(name, host string, kind, rev int, values a) {
			id := fake("ID"+name, 32)
			version := uint64(rev)
			if n >= 7 {
				version++
			}
			if n == 6 && kind == 2 && os.Getenv("INTEROP_FAULT") == "rewrite" {
				version++
			}
			wrap := kdf(lk, "wrap", cat(vault, locker, id, u64(version)), 32)
			it := itemBox(wrap, fake(fmt.Sprint(name, version), 32), vault, id, version, enc(m{1: id, 2: kind, 3: rev, 4: a{host}, 5: values, 7: rev}))
			entries = append(entries, m{1: id, 2: name, 3: kind, 4: a{host}, 5: a{put(it), version}})
		}
		if n >= 2 {
			pw, rev := q.Password, 1
			if n >= 6 {
				pw = q.Updated
				rev = 2
			}
			add("bank", "bank.example", 1, rev, a{a{2, 1, "Password", b(pw)}, a{2, 2, "User name", b("sam")}})
		}
		if n >= 4 {
			add("orders", "db.example", 2, 1, a{a{2, 5, "Current", q.Value}})
		}
		bk := box(book, kdf(lk, "book", cat(vault, locker), 32), vault, locker, nn, enc(m{1: locker, 2: sorted(entries)}))
		sheet := m{1: n, 3: a{m{1: locker, 2: "Main", 3: a{put(bk), nn}}}, 4: k, 5: f, 6: a{}, 7: n}
		h := m{1: vault, 2: n, 5: old[6], 6: signer.id}
		if n > 1 {
			sheet[2] = old[4]
			h[4] = old[4]
			h[7] = hash("record", enc(old))
		}
		next[4] = link(cover, "cover", sheet)[0]
		h[3] = next[4]
		if c.plan != nil {
			next[6] = old[6].(int) + 1
			c.plan = with(c.plan, m{1: h[7], 4: reg, 5: old[14], 6: next[4], 7: 1788020000})
		}
		c.record = next
		c.head = h
		entryBytes = entryBox(root, vault, nn, previous, c)
		previous = put(entryBytes)
		old = next
	}
	halves := []string{}
	for i := 1; i <= 2; i++ {
		part := zero
		if i == 2 {
			part = root
		}
		x := cat(b{1, 1, byte(i)}, digest(root)[:8], part)
		halves = append(halves, base32(cat(x, hash("kit", x)[:4])))
	}
	n := uint64(q.N)

	if err := json.NewEncoder(os.Stdout).Encode(map[string]any{"halves": halves, "vault": vault, "register": fmt.Sprintf("%x", reg), "tip": tip(n, entryBytes), "recordDigest": hash("record", enc(old)), "store": store}); err != nil {
		t.Fatal(err)
	}
}
