# Local verification

The modern Lean build completed successfully (6,263 build jobs). All four Solution theorem axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The only intentional proof placeholders are the four Challenge statements.

The Challenge source was copied byte-for-byte and separately compiled against the pinned canonical Mathlib dependencies, with no project proof imports. The toolchain's bundled exporter was used for the four theorem names, the permitted axioms and the required primitive and quotient declarations. The SHA-256 of the isolated Challenge and Solution exports was:

- Challenge: `a958ded947c7066b20ec7c09f5c17525f35822bf081c8261d6680bd8486eb367`.
- Solution: `5862ed03762e1c0de52a5c76d59cc01d8d863f1dd6582e9035698f219701b15f`.

The pinned `lake comparator` accepted the statement comparison and axiom-check stages on those exports. The local operating environment did not allow the comparator's isolated network namespace, so its bundled kernel subprocesses could not start. This was an environment error, not an actual kernel rejection. Running the stock bundled kernels independently on the same exact Solution export gave the following exit codes:

| Kernel | Exit code |
| --- | ---: |
| Lean checker | 0 |
| NanoDa | 0 |
| con-ron (verified mode) | 0 |

Con-ron accepted 39,552 declarations in verified mode. The local checks are not a claim that Palomar's isolated pipeline has run. The registry will independently verify the exact public pinned repository snapshot.

## Whole-project critical audit

A subsequent full-build audit found one auxiliary module, SameGame.Overlap, still using the old List.Chain API. It was migrated to List.IsChain and isChain_cons_cons with the same propositions and proof. All 121 original project modules and the SameGame root, the independent Challenge, and the Solution now compile, 6,270 jobs. The original and migrated source module filename sets match exactly. The transitive import closure of SameGame contains all 122 project files. The complete safe-declaration audit reached exactly three permitted foundational axioms. The original four-statement target exports and verification results above remain scoped to those same four declarations; the auxiliary module is outside that comparator proof closure.

```text
'SameGame.Binary.overlap' depends on axioms: [propext, Quot.sound]
'SameGame.Binary.length_obstruction' depends on axioms: [propext, Quot.sound]
'SameGame.RankOne.example_at_rank_one' depends on axioms: [propext, Quot.sound]
Audited 3777 safe declarations in 122 project modules.
Excluded 24 unsafe/partial compiler declarations.
Axioms reached: [Quot.sound, Classical.choice, propext]
```

For reproduction, copy audit/FullAudit.lean.txt to a temporary file ending in .lean and execute lake env lean on it after the full build.
