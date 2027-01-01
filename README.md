<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
  <img src="assets/logo.svg" alt="DS Vault logo" width="120" height="120">
</picture>

# DS Vault contracts

**The rules behind one vault for every secret.**

[DS Vault](https://github.com/defensestation/ds-vault) · [Format](format/README.md) · [Proofs](proofs) · [Help us review](REVIEW.md)

</div>

These are the rules that every DS Vault app follows, whoever builds it and in whatever language. An app can be written by a person or by an AI agent. The rules are the same.

| Folder | What it holds |
|---|---|
| [format](format/README.md) | [Core](format/core/README.md), [features](format/features/README.md), [protocols](format/protocols/README.md), [backends](format/backends/README.md) and the compatibility table |
| [conformance](conformance/README.md) | Synthetic fixture generator, independent verifier, test drivers and the rule-to-test map |
| [proofs](proofs) | 461 theorems about the rules, checked by [Lean](https://lean-lang.org/) |
| [REVIEW.md](REVIEW.md) | What we claim, what we don't, and the questions we'd like experts to answer |

[Pin the rules, tests, proofs and AI skill together](RELEASES.md). Official releases require a publisher signature. Each builder can require an additional reviewer. A published release never changes. An incompatible vault migration needs explicit owner approval.

## Check it yourself

```sh
node conformance/bundle.mjs
cd format
node check.mjs format.json      # reads the test files, 862 checks
go run . | cmp - format.json    # makes them again
cd ../proofs
python3 -B check.py             # checks every theorem
```

You need Node 20, OpenSSL 3.5, Go 1.26 and Python 3.10, each or newer, and Lean 4.32.2 through [elan](https://github.com/leanprover/elan).

## Check different clients together

The [interoperability suite](conformance/interop.md) tests two or three builds on one synthetic vault, from creation and edits through recovery and re-enrollment. Each app uses its own code and local state. The common interface exists only in the test harness.

We’ve run the suite with scripted responses and signed synthetic snapshots. Next we want to see it run with apps from different builders. When you have two implementations, run the suite in both directions and [report which builds, operations and shared dependencies you tested](conformance/interop.md#report-the-result).

[Scenario checks](proofs/ScenarioChecks.lean) exercise ID allocation, folder relationships, trustee release timing, approval key retirement, passkey payments, service register freshness and migration consent. They run alongside the backend, continuity and unlock scenarios.

## What the proofs cover

| Question | Files |
|---|---|
| Can storage bring back an old version or hide a split? | [Backend](proofs/Vaults/Backend.lean), [CloudVault](proofs/Vaults/CloudVault.lean) |
| Who may add devices, change keys or recover a vault? | [Continuity](proofs/Vaults/Continuity.lean), [Approvers](proofs/Vaults/Approvers.lean), [Trustees](proofs/Vaults/Trustees.lean) |
| What can a device do after it was shut out? | [Handover](proofs/Vaults/Handover.lean), [Aftermath](proofs/Vaults/Aftermath.lean), [Readers](proofs/Vaults/Readers.lean) |
| Does one broken encryption method open anything? | [Hybrid](proofs/Vaults/Hybrid.lean) |
| How does a vault unlock, and what opens it again? | [Unlock](proofs/Vaults/Unlock.lean) |
| Does sharing reach only the right person? | [Letters](proofs/Vaults/Letters.lean) |
| Where can a passkey be used, and what does a payment confirm? | [Passkey](proofs/Vaults/Passkey.lean) |
| Can a password change lock a service out? | [Rotation](proofs/Vaults/Rotation.lean), [Leases](proofs/Vaults/Leases.lean) |
| Can a program or agent do more than the owner allowed? | [Requests](proofs/Vaults/Requests.lean), [Asking](proofs/Vaults/Asking.lean) |

**The proofs are about the rules, on ideal keys and signatures.** They don't prove that an app follows the rules or that the encryption itself holds. To test an app, use the [conformance drivers](conformance/README.md) directly or through the [skill](https://github.com/defensestation/ds-vault-skill). Then have it reviewed.

## Changing a rule

The format in this repository decides. The skill carries a copy, and `check-copy.mjs` there finds any difference.

## Licence

**Free for people. Free inside your company. Talk to us if you sell it.**

- **Personal and other noncommercial use** is free under the [PolyForm Noncommercial License](LICENSE.md).
- **Use inside your own company** is free under the [PolyForm Internal Use License](LICENSE-INTERNAL-USE.md).
- **Selling it, or hosting it for customers,** needs [written permission](COMMERCIAL.md). We intend to allow most requests.
- **Contributors** can [earn commercial permission](CONTRIBUTING.md#what-you-can-earn) through their work.
