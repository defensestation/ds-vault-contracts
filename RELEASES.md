# Pin a DS Vault release

The [release rules](format/core/releases.md) distinguish a publication from a vault format change. During review you can pin a development snapshot locally. Creating a pin does not publish a release or authenticate its publisher.

## Verify an official release

Every official release needs a publisher signature. Use a trusted copy of [pin.mjs](pin.mjs), Node 20 or newer, and OpenSSL 3.5 or newer. Select the intended release ID and publisher public key independently of the download. For the official channel this must be a trusted Defense Station key. The verifier checks the key you supply. It cannot establish who owns that key.

The commands below use an illustrative ID and paths. There is no production key or signed release in this checkout. Run from a clean contracts extraction with the skill alongside it. Keep the verifier, public keys and local policy outside the extraction. Verify **before** executing downloaded code, loading the skill or opening a build cache.

```sh
node /trusted/pin.mjs verify ../vault.lock . ../ds-vault-skill/ds-vault v1-example /trusted/publisher.der ../publisher.sig
```

An organization can require a reviewer. In that case always supply both pairs, even when a file is missing. Configure the command in trusted local automation. Never let the download decide which arguments to pass.

```sh
node /trusted/pin.mjs verify ../vault.lock . ../ds-vault-skill/ds-vault v1-example /trusted/publisher.der ../publisher.sig /trusted/reviewer.der ../reviewer.sig
```

A nonzero exit stops installation. Keep the verified lock in your project and reject any conflict with a previously saved lock for that ID. Check your local update policy again before activation. Verification alone does not establish freshness, reviewer independence beyond distinct keys, app binary provenance or the safety of the contents.

## Save a reviewed snapshot

Keep the exact source revisions or archives so another builder can recover the same files. From a reviewed contracts checkout with the skill repository alongside it, run the following once. Use a fresh filename for every snapshot.

```sh
node conformance/bundle.mjs
node ../ds-vault-skill/check-copy.mjs .
node pin.mjs create ../vault.lock . ../ds-vault-skill/ds-vault
```

Keep the lock file in the consuming project's version control and record its printed SHA-256 digest, the release identifier when available and the tested capabilities. The command refuses to replace an existing lock. Do not regenerate a pin to dismiss a mismatch.

## Check a selected snapshot offline

Use your trusted copy of [pin.mjs](pin.mjs) and previously selected lock file. Check a clean extraction before loading the skill, running downloaded tests or building proofs. The last argument is the installable folder containing SKILL.md.

```sh
node pin.mjs check ../vault.lock . ../ds-vault-skill/ds-vault
```

A mismatch exits with an error. Restore the selected files or review a new release separately. A matching pin shows that the files match the selected snapshot. Someone who can replace both the lock and the files can defeat that comparison. Use `verify` for official releases. Neither `create` nor `check` verifies signatures.

## Prepare a detached signature

After checking a release candidate, generate the exact statement on a trusted system. The publisher and reviewer should each verify the files themselves. The reviewer uses the role `reviewer` in place of `publisher`.

```sh
node /trusted/pin.mjs statement ../vault.lock . ../ds-vault-skill/ds-vault v1-example publisher > ../publisher.statement
```

Stop on command failure. Have the selected signer sign the exact statement bytes with a dedicated release key. Keep production private keys out of this checkout. For a disposable test key the equivalent [OpenSSL command](https://docs.openssl.org/3.5/man1/openssl-pkeyutl/) is shown below.

```sh
openssl pkeyutl -sign -rawin -inkey test-key.pem -in ../publisher.statement -out ../publisher.sig
openssl pkey -in test-key.pem -pubout -outform DER -out ../publisher.der
```

The signature uses [ML-DSA-87](https://docs.openssl.org/3.5/man7/EVP_SIGNATURE-ML-DSA/) with an empty context, no external prehash, a raw detached signature and a DER SubjectPublicKeyInfo public key. The statement starts with three ASCII lines, each ending in LF. They contain `DS Vault release 1`, the role (`publisher` or `reviewer`) and the release ID. Append the exact lock bytes, including their final LF. IDs are 1–128 ASCII characters, start with a letter or digit and permit letters, digits, periods, underscores and hyphens.

Keep the lock and detached signatures alongside the artifacts. Verify the complete result with the selected trusted keys before publication. This tool has no signing service, key registry or automatic update mechanism.

## What the pin covers

The lock records SHA-256 digests of four trees. These are the format including fixtures, conformance including test sources, proofs including the Lean toolchain declaration, and the full installable skill including its examples. For each tree the checker hashes compact JSON containing ordered pairs of relative path and file SHA-256 in lowercase hex. It walks directories depth first in JavaScript string sort order, uses forward slashes and reads file bytes unchanged.

Use clean trees with original line endings. Symbolic links and special files are rejected. Finder metadata files and the proofs/.lake build cache are excluded. The verify command rejects an extraction containing proofs/.lake. Build from clean sources. The pin excludes empty directories, file permissions, repository material outside those trees, installed tools and app binaries. Preserve the lock file bytes exactly.

The [Lean model](proofs/Vaults/Release.lean) separates software promotion from owner consent to an incompatible vault migration. It assumes authenticated inputs and verified staging. [Examples](proofs/ScenarioChecks.lean) include a changed source, a substituted release, missing approvals and failed staging. No v2 converter or release signing service is provided.
