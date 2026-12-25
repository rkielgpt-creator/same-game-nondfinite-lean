# Non-D-finiteness of the winning-word series for one-dimensional Same Game

This Lean development reproduces the four principal formal statements of Ryan Kielhorn's manuscript dated 15 December 2026, [Zenodo version 1](https://doi.org/10.5281/zenodo.25265688).

A move deletes an entire maximal constant run of length at least two. A winning word is a word from which a finite sequence of legal moves reaches the empty word. Each distinct winning word contributes once to its length's count, irrespective of how many successful plays it admits.

## Formal statements

| Declaration | Manuscript | Result |
| --- | --- | --- |
| `SameGamePalomar.winning_series` | Theorem 1 | For every alphabet of size at least three, the distinct winning-word generating series is not D-finite and the sequence satisfies no nontrivial eventual recurrence with complex polynomial coefficients. |
| `SameGamePalomar.prime_sections` | Theorem 3 | Let a and b be signed integer sequences with at most exponential growth. Assume a satisfies a nontrivial eventual recurrence with integer polynomial coefficients, and, for each fixed positive n, a(pn) ≡ b(n) modulo p holds for all sufficiently large primes p. Then b also satisfies a nontrivial eventual polynomial recurrence, and there is a constant c > 0 such that a(pn) ≡ b(n) modulo p holds simultaneously for every positive integer n ≤ cp, for all primes outside an exceptional set with summable reciprocals. |
| `SameGamePalomar.first_win` | Theorem 4 | An explicit ternary construction with polynomially bounded length and finite first winning exponent greater than 2^(m^3). |
| `SameGamePalomar.winning_language` | Corollary 18 | Context-freeness, inherent ambiguity and exclusion of grammars satisfying the stated rightmost-handle LR(k) condition. |

The Challenge states these results independently using Lean and Mathlib. The Solution uses the original released proofs, migrated to the Lean module system and the pinned Mathlib version. The Challenge intentionally leaves theorem bodies open for the statement comparator; the Solution is the proof target.

## Reproduction

The original archive and manuscript remain available at the DOI above. The published supplement's MD5 was `ec38711ee4a57cab66a4544f7b621535` and its SHA-256 was `18ae7f847f7a4d24f95033725ed16a8e2448e87094b7af23685c17ba0fd26f9e`. The archive checksum manifest was checked before migration. The migration uses Lean v4.36.0-rc2 and Mathlib revision `69552756cd8a2d2d48763cf7279fd814d6a1224d`.

```sh
lake exe cache get
lake build SameGame SameGameSolution SameGameChallenge
```

Run the Palomar statement comparator with `comparator.json` for the independent theorem-type and axiom checks. This record concerns machine-checked propositions in the cited version, not a claim of human peer review or priority.

## Attribution and disclosure

The original manuscript credits Claude Fable 5.2 and GPT Astra 6.3 with nearly all mathematical discovery and proof development, under Ryan Kielhorn's direction. It also discloses AI-generated formalization, computational supplements, figures and exposition. ChatGPT Dot prepared the modern Lean migration and independent Challenge statement file. The listed mathematical background sources include the work of Biedl et al. on Clickomania, Burns and Purcell on the binary winning series, and Chomsky and Schützenberger on context-free languages. The complete bibliography is in the original manuscript.

The published material is licensed CC BY 4.0. See [LICENSE](LICENSE).

The complete project import closure, including every numbered lemma and auxiliary module in the original concordance, was rebuilt and independently axiom-audited. See VERIFICATION.md. Only the four principal statements are compared by Palomar; the other source proofs are included and compiled.
