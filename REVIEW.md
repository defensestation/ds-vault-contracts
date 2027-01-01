# Help us review DS Vault

We designed DS Vault, wrote the proofs and wrote the test programs. **We'd like people outside the project to check all of it.** This page says what we claim, what we don't, and where we have doubts.

## What to review

| Document | What it defines | Priority |
|---|---|---|
| [The format](format/README.md) | Keys, boxes, history, devices, recovery, sharing, backends | 1 |
| [services.md](format/protocols/services.md) | A host that acts for programs and AI agents | 2 |
| [connect.md](format/protocols/connect.md) | A browser extension that asks the app for one login | 3 |

The [format index](format/README.md) links all normative pages. Review each operation alongside its feature rules, protocol and [test coverage](conformance/README.md#where-to-check-a-rule).

The [interoperability driver](conformance/interop.md) has been exercised with scripted responses and synthetic signed snapshots. We still need independently built apps to run it. Report the exact revisions and any shared code.

The [release model](proofs/Vaults/Release.lean) checks the [migration guard](format/core/releases.md#incompatible-migrations) assuming authenticated consent, accurate policy checks and verified staging. Version 1 defines no migration encoding. The [release verifier](RELEASES.md) checks a mandatory publisher signature and any locally required reviewer signature. The Lean model assumes accurate signature verification and local trust inputs. Test keys exercise the verifier. Production key distribution and rotation remain open.

## What we claim

The attacker controls the storage and the network, and may have a copy of everything ever stored. They don't control a device that is unlocked.

| Claim | Where | Proof |
|---|---|---|
| A rejected report cannot start a modeled session. Closing retires all outstanding loans. An old ticket cannot return a value even after arbitrary later operations. | [Runtime protections](format/core/runtime.md) | [RuntimeProtection](proofs/Vaults/RuntimeProtection.lean) assumes accurate capabilities and findings, unbounded fresh IDs and atomic transitions. |
| Storage learns no contents, names or folders. It does see sizes, times and the order of saves. | format 3, 4 | None for the ciphers. We assume them. |
| Nobody without a listed device or the needed approval keys can make a change that a device accepts. | format 6 | [CloudVault](proofs/Vaults/CloudVault.lean), [Continuity](proofs/Vaults/Continuity.lean) |
| A device never goes back to an older version than it has accepted, and notices two histories when it sees both. | format 11, 12 | [Backend](proofs/Vaults/Backend.lean) |
| A device that was left out of a root change reads nothing saved later, apart from a marked locker. | format 6 | [Handover](proofs/Vaults/Handover.lean), [Aftermath](proofs/Vaults/Aftermath.lean) |
| A stolen device can't add recovery or its own approval keys, even together with the owner key. | format 6 | [Continuity](proofs/Vaults/Continuity.lean), [Approvers](proofs/Vaults/Approvers.lean) |
| A successful [recovery](format/protocols/recovery.md#complete-recovery) requires at least one matching source copy for every reachable old box. | format 8 | [Continuity.recovery](proofs/Vaults/Continuity.lean) assumes authenticated source links and accurate storage observations. It cannot see links hidden inside a closed extra lock or verify a client's traversal. |
| Sealed keys stay secret while either ML-KEM-1024 or X25519 holds. | format 1 | [Hybrid](proofs/Vaults/Hybrid.lean), symbolic only |
| Family shares from one trustee fit every possible root. For Business, any two trustees hold nine of ten parts, any three hold all ten, and the ten parts reconstruct the root. | format 8 | [Trustees](proofs/Vaults/Trustees.lean), covering the share layout and XOR, excluding public commitments and actual message handling |
| ChangeRoles preserves the owner, excludes recipients from approval and retires keys that lose their last role. | format 6 | [Approvers](proofs/Vaults/Approvers.lean), assuming verified signatures and recovery authority |
| A letter is accepted only from a checked person, once, and never replaces a newer one. | format 9 | [Letters](proofs/Vaults/Letters.lean) |
| A passkey signs in only on its own website, and website data leaves only with an approved sign-in. | format 5 | [Passkey](proofs/Vaults/Passkey.lean) |
| A payment is signed exactly as it was shown, by a verified person, and can't serve as a sign-in. | format 5 | [Passkey](proofs/Vaults/Passkey.lean) |
| A service never gets the root, a signing key or a wrapping key. | services | [Rotation](proofs/Vaults/Rotation.lean) |
| A web request takes a secret only to a listed website, and no plain copy comes back. | services | [Requests](proofs/Vaults/Requests.lean) |
| An agent does nothing that needs a yes unless a person agreed to those exact bytes, and one yes is good for one use. | services | [Asking](proofs/Vaults/Asking.lean) |
| Every temporary login ends once a host runs, also after a crash. | services | [Leases](proofs/Vaults/Leases.lean) |

## What we don't claim

- **An unlocked device that is taken over loses everything it can open.** The same goes for the host.
- A host may reuse a verified register view for less than 60 seconds. [Service grace](format/protocols/services.md#register-freshness) is disabled by default. Enabling it may delay revocation during an outage for up to 900 seconds from the last verification. The [Lean check](proofs/Vaults/Workspaces.lean) assumes correct elapsed time and outage classification.
- Anyone who opened a secret may have kept it. Changing the root doesn't take copies back.
- [Encrypted service caches](format/features/secrets.md#protecting-cached-values) reduce the time plaintext stays in memory. A signature test or protocol transcript cannot check memory handling. Review buffer ownership, process isolation, diagnostics, swap and runtime copies separately.
- The proofs are about rules on ideal objects. The runtime model checks the findings required for each role and capability. It does not verify the report parser, actual memory erasure, timing, OS enforcement, AES, ML-KEM, ML-DSA or a running client.
- Without a mirror, storage can show two devices two different histories for as long as they never compare.
- Any device that can save can add applications, permissions and rules, and can answer an agent's question. In a shared vault that means every such member.

## Where we have doubts

Please start here.

1. **Our own hybrid.** ML-KEM-1024 with X25519, joined by HKDF-SHA-384 over both secrets and a digest of all messages and keys. The IETF pairs ML-KEM-1024 with P-384. Is our derivation sound, and is this pair acceptable?
2. **Signatures use ML-DSA-87 alone.** Should approvals and the history have a second method?
3. **The derived nonce.** `SEAL` takes key and nonce from HKDF, with a digest of the salt and the associated data as context. Is anything lost compared with a plain AEAD?
4. **Which boxes commit to their key?** Entries carry a check value. Items, deliveries, pairing messages and drops don't. Can someone inside the system use one box that opens in two ways?
5. **Pairing and handover** mix the KEM secret with a second secret by joining them as HKDF input. Are the lengths and labels enough to keep the uses apart?
6. **Approvals over one exact record.** Is there any order of plans, saves and retries that gives an approval a second effect?
7. **The owner record table.** Section 6 lists which fields each action changes. Is there a field that an action should change or check, and doesn't?
8. **The unlock box.** A password through Argon2id is joined with a secret of the device. Does a copied box, or a stolen device with a weak password, give more than we say?
9. **The session of an extension** has no fresh key exchange. Someone who records it and later steals the connection key can read it. Services do have one. Should extensions?
10. **Addresses in web requests.** We refuse every second way of writing a path that we know of. Which one did we miss?
11. **Taking a secret out of an answer** finds the forms that we list. Is there a common one that we don't?
12. **Hidden channels.** A dishonest client can hide key bits in salts, padding choices or version numbers. We detect none of that.
13. **Payments with a passkey.** A shop's page starts them and names the payee. Does the window show enough for a person to notice a dishonest shop? We always sign an empty `icon`. Do banks accept that?
14. **What storage can infer** from sizes, times and which boxes change together.

## What we checked ourselves

- **Lean:** 461 named theorems in 49 files, on the standard axioms only. The files linked above belong most closely to these documents. The others are the models that they build on.
- **Test data:** a Go program writes it. A Node program with its own reader checks it, and shares no code with the first. 862 checks pass, most of them refusals. One person's reading of the text may still be in both.
- **Earlier test coverage.** Before the Business preset, we removed each of the reader's then 244 checks in turn. The tests noticed all but two removals. One showed only because the program never finished. Node itself refuses an X25519 result of zero, and two entry slots with the same key fail on the check value. The new trustee and administrative role checks still need that exercise.
- **Clients:** testers for whole programs are in [conformance](conformance/README.md) and packaged in the [skill](https://github.com/defensestation/ds-vault-skill), also for hosts, services and the MCP server for AI agents. They ran against our own reference programs only. We planted mistakes in those programs to see that the testers notice them.

## Run it

You need Lean 4.32.2, Python 3.10, Go 1.26, Node 20 and OpenSSL 3.5, each or newer except Lean.

```sh
(cd proofs && python3 -B check.py)
cd format
go run . | cmp - format.json
node check.mjs format.json
```

## What we'd like back

For each finding: the section, what an attacker needs, what they gain, and an example if you have one. Say also which parts you didn't look at. Questions about unclear sentences are findings too, because other people will build from this text.

Report anything that could harm someone [privately](SECURITY.md). Everything else can be a public issue. When a finding changes the format, we add a refusal to the test data, so that every client gets tested for it.
