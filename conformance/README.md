# DS Vault conformance

The v1 contract bundle consists of [format](../format/README.md), the synthetic [format.json](../format/format.json), [Go fixture source](fixtures/generate.go), an independent [Node verifier](reference/reader.mjs), and [drivers](scripts). Pin the contracts revision and include it with your report. All secrets here are public. Run only with disposable test storage.

## Run the checks

From the contracts root, with Node 20+ and OpenSSL 3.5+ available, run

```sh
node conformance/bundle.mjs
node --test conformance/tests/recovery.test.mjs
node format/check.mjs format/format.json
node conformance/scripts/test-client.mjs --group core -- node conformance/reference/core-adapter.mjs
```

The last command demonstrates the test interface against our own verifier. Substitute your program after `--`. It is launched once per request. Read one JSON object on stdin, write one JSON object on stdout and exit successfully. Encode bytes as base64, box addresses as lowercase hex and 64-bit numbers as decimal strings. On invalid input return `{"refused":true}`. A crash or timeout fails the test.

## Choose a claim

The [compatibility table](../format/README.md#14-compatibility) defines the requirements. Test groups are for developers. They add no runtime configuration.

- **Core reader** uses `test-client.mjs --group core`. It exercises the same refusal cases as reading, including an unknown history action, invalid approvals, rollbacks and mismatched contents. It asks for an inventory in place of decrypted credentials. The reader still authenticates and validates every accessible item.
- **Secrets edit** additionally uses `test-save.mjs --group secrets`. A writer edits one application secret in a vault containing a login, a key handle, three passkeys and a note with two files. The verifier checks the new history, log, revision, item key, value, links and unchanged entries. This case does not exercise rotation, crash recovery or concurrent writers.
- **Full clients** keep the existing `test-client.mjs` groups `reading`, `opening` and `all`, plus the original `test-save.mjs` suite. Run the two narrower groups separately if claiming them. Existing adapters need no new operations to run their previous suites.

- **Cross-implementation tests** use [test-interop.mjs](scripts/test-interop.mjs) with two or three commands. Follow the [interoperability guide](interop.md) for app steps, pairing and reporting. This is an optional test of a particular combination of builds.

### Runtime evidence

For every production build handling secrets, test [runtime protections](../format/core/runtime.md) on each target and [check the report](../format/core/runtime.md#checking-the-report). Run `node --test conformance/tests/runtime.test.mjs` from the contracts root to exercise the checker across all 16 profiles. These synthetic reports test the checker only.

### Recovery checks

The [reference tests](tests/recovery.test.mjs) read the old vault with `readVault({ ...input, recovery: true })`. They exercise missing and damaged file pieces, restoration from a matching backup, a missing log page and an extra lock. A normal inventory read can succeed while [recovery](../format/protocols/recovery.md#complete-recovery) must stop.

Use [test-app](scripts/test-app.mjs) to check refusal before replacement sheets, an unchanged register and retry after repair. [test-change](scripts/test-change.mjs) checks refusals with the recovery key, with additional owner and loss keys, and with Family and Business trustees when supported. These drivers require working adapters. Passing the reference tests alone covers neither a full app nor a real recovery.

### Service register checks

Run `node conformance/scripts/test-service.mjs --group freshness -- <host adapter>` to exercise [register freshness](../format/protocols/services.md#register-freshness) without a web listener. The ordinary service suite runs these cases too. The trusted harness can set two independent integers in `start`. The register setting `offlineGraceSeconds` defaults to zero. The [encrypted cache lifetime](../format/features/secrets.md#protecting-cached-values) for `get` uses `fresh`, which defaults to 60 seconds. The group checks that default and owner overrides of 15 and 3,600 seconds. Neither field belongs in a service request. The tests cover a failed refresh at 60 seconds, explicit 120- and 900-second deadlines, one-use approvals and suspension on reconnect. These tests simulate the register. Report the focused group separately from full service compatibility.

### Core adapter

See the [test adapter](reference/core-adapter.mjs). The following operations exchange synthetic keys with the harness. Never expose this interface to a caller, browser helper or backend.

| Operation | Input besides `op` | Result |
|---|---|---|
| `follow` | `vault`, `root`, `tip`, `boxes`, optional `accepted`, `device` or `newRoot` | `number`, `record`, `recordDigest`, `root` |
| `cover` | `key`, `vault`, `version`, `box` | `{"ok":true}` |
| `inventory` | Same as follow plus `extraSecrets` by locker ID | Exactly `number`, `recordDigest`, `closed` (locker names) and `items` |
| `save` for secrets edit | Inventory inputs plus signing device, `now` in minutes and `changes` | `tip` and `boxes` containing the new boxes |

`accepted` gives the prior `tip` and owner `record`. An optional `head` supplies the previously verified head statement as base64. If omitted, use the accepted digest chain to locate the head when a sync has no new one. If absent, use the [starting rules](../format/core/reading.md). `boxes` maps digest to bytes. For a handover, `device` contains `id` and `seed`. For a save it includes `id`, `signingSeed`, `signingKey` and `kemKey`. Each inventory item contains only `id`, numeric `kind`, `version` and `digest`. Order is immaterial. For a secrets edit the change has `do` equal to `edit`, the `item` ID, `label` and replacement `value`.

## Item identity in the reference reader

The [reader](reference/vault.mjs) indexes accessible items by ID. Use `items.byId(hexID)` for a row containing `id`, `locker` (both lowercase hex), `name` and `item`. Use `items.named(name)` for all matching rows. Iterating `items` yields every name and item pair, including repeats. The single-result `items.get(name)` returns the item for a unique name, returns undefined for an absent name, and throws for an ambiguous name. Pick an ID before acting.

The reading and core groups include two signed renames. One creates the same name within a locker and the other across lockers. Both must preserve all seven item IDs.

## Where to check a rule

Driver names below stand for `scripts/test-NAME.mjs`. The final column points to related [Lean models](../proofs/Vaults). A model covers specified properties under its assumptions. It does not certify the driver, implementation or cryptographic libraries.

| Rule | Verifier or example | Drivers | Related models |
|---|---|---|---|
| [Encoding, keys and boxes](../format/core/README.md) | [Primitives](reference/primitives.mjs) | client | Hybrid, Protocol |
| [Objects](../format/core/objects.md), [reading](../format/core/reading.md) | [Vault](reference/vault.mjs), [items](reference/items.mjs), [structural validation](reference/validation.mjs) | client, save, app | Collections, LockerIdentity, Attachment |
| [History and authority](../format/core/history.md) | [History](reference/history.mjs) | client, change, team | CloudVault, Approvers, Continuity, Readers, Handover |
| [Unlock](../format/core/unlock.md), [pairing](../format/protocols/devices.md), [recovery](../format/protocols/recovery.md) | [Protocols](reference/protocols.mjs) | client, app, features, change | Unlock, Trustees, RecoveryProtocol |
| [Cross-implementation handoffs](interop.md) | [Checkpoint verifier](scripts/interop.mjs) | interop | No proof of implementation interoperability |
| [Sharing](../format/protocols/sharing.md) | [Protocols](reference/protocols.mjs) | features, share | Letters, Exchange |
| [Logins, codes, cards, passkeys and files](../format/features/README.md) | [Credentials](reference/credentials.mjs), [items](reference/items.mjs) | features, save, app, connect, site (manual) | Passkey, Attachment |
| [Storage and saves](../format/core/storage.md), [backends](../format/backends/README.md), [activity](../format/protocols/activity.md) | [Vault](reference/vault.mjs), [checks](reference/check.mjs) | backend, server, team, features | Backend, Placement, Rounds |
| [Local drafts](../format/features/offline.md) | Driver scenarios | app, team | No draft-specific model |
| [Permissions](../format/features/permissions.md), [service operations](../format/protocols/services.md), [approvals](../format/protocols/approvals.md) | [Services](reference/services.mjs), [stand-in host](scripts/stand-in-host.mjs) | features, service, caller, mcp | Workspaces, Rotation, Leases, Requests, Asking |

## Check the reference reader

Run `node --test conformance/tests/consistency.test.mjs` for focused checks of extension keys, owner records, unchanged tips, covers, folders, approvals, trash and stored requests. These tests exercise the verifier directly and are counted separately from the format fixtures. The core driver also exercises a second sync at the same tip and a cleanup that retains the existing cover.

## Test the interoperability driver

From the contracts root run `node --test conformance/tests/interop.test.mjs` with Go 1.26+, Node and OpenSSL. This compiles a temporary Go fixture producer and exercises the driver against scripted responses, including deliberate failures. The replay uses shared test state and skips real pairing and device storage. It demonstrates driver behavior only.

## Update a bundle

After reviewing changes, regenerate the fixture with Go 1.26+ from `format/`, run the checks and review the diff. From this repository's root run `node conformance/bundle.mjs --write` to refresh [checksums](scripts/checksums.txt), then verify without the flag. The checksums detect accidental edits to the drivers, test data and verifier. They do not establish who published them. Verify the skill copy from its repository. Run [proofs](../proofs/check.py) separately.
