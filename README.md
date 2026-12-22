# qec-33-11-7-lean4: Machine-Checked Pure-Kernel Lean 4 Proof of the `[[33, 11, 7]]_2` Quantum Stabilizer Code

Self-contained Lean `4.36.0` + Mathlib pure-kernel formalization (zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) certifying a pure `GF(4)`-linear Hermitian self-orthogonal **`[[33, 11, 7]]_2`** quantum stabilizer code.

Relative to Markus Grassl's live benchmark table at [`codetables.de`](https://codetables.de), this code strictly improves the best known binary quantum stabilizer code lower bound at `(n, k) = (33, 11)` from `d_LB = 6` to **`d = 7`** (`WORLD_FIRST_UNTOUCHED`).

## Code Construction

Under the Calderbank-Rains-Shor-Sloane (1998) `GF(4)` Hermitian stabilizer construction, a `GF(4)`-linear `[n, s]` code `C` with `C <= C^perp_H` and dual minimum distance `d = wt_min(C^perp_H)` yields a pure `[[n, n - 2s, d]]_2` binary quantum stabilizer code.

Here `n = 33`, `s = 11`, `k = n - 2s = 11`, and the `11 x 33` generator matrix `H = [I_11 | A_1 | A_2]` is 1-generator 3-quasi-twisted with shift modulus `x^11 - omega^2` (`omega^2 + omega + 1 = 0` in `GF(4)`):

- `genBlock1 = [omega^2, omega^2, 1, omega^2, omega^2, 0, 0, 1, 1, omega^2, omega]`
- `genBlock2 = [1, 1, omega^2, 0, 1, omega^2, omega^2, 0, 1, 0, omega^2]`

## Proof Architecture (Pure Kernel, Zero `native_decide`)

All six theorems are verified purely inside the Lean 4 kernel without `native_decide` or external oracles:

1. **Hermitian self-orthogonality (`QEC33_11_7.hermitian_self_orthogonal`)**:
   Proves `H * H^dagger = 0` over `GF(4)` for all `i, j : Fin 11`.
2. **Exact rank (`QEC33_11_7.stabilizer_full_rank`)**:
   Proves `GF(4)`-linear independence of all `s = 11` rows of `H` (immediate from the systematic `I_11` prefix), certifying `k = 33 - 2 * 11 = 11` logical qubits.
3. **Purity and lower bound `d >= 7` (`QEC33_11_7.dual_min_distance_ge_seven`)**:
   Uses a meet-in-the-middle split of any nonzero vector `v in C^perp_H` of Hamming weight `<= 6` into two disjoint-support vectors `a, b` of weight `<= 3` with identical syndromes, combined with the order-33 `omega^2`-constacyclic automorphism group `tau` (acting on syndromes by `sigma`). Orbit reduction collapses all weight `<= 3` vectors to **4,611 canonical orbits**, whose distinct canonical syndromes and absence of fixed-point collisions are checked inside the Lean kernel via a balanced BST lookup certificate proved by `rfl`.
4. **Logical minimum distance `>= 7` (`QEC33_11_7.logical_min_distance_ge_seven`)**:
   Immediate corollary of `dual_min_distance_ge_seven` for every `v in C^perp_H \ C`.
5. **Exact distance `d = 7` (`QEC33_11_7.witness_exact_distance_seven`)**:
   Exhibits an explicit weight-7 vector `witness in C^perp_H \ C` supported at coordinates `{4, 10, 11, 16, 17, 19, 20}` with entries `(omega^2, omega, omega^2, omega, omega, omega, omega)`, proving `InHermitianDual witness`, `not InStabilizerCode witness`, and `hammingWeight witness = 7`.
6. **Combined certification (`QEC33_11_7.quantum_code_33_11_7_parameters`)**:
   Conjunction of Theorems 1 through 5.

## Formalized Theorems

All six public theorems are declared in `Challenge.lean` and proved in `Solution.lean` (without importing `Challenge.lean`):

- `QEC33_11_7.hermitian_self_orthogonal`
- `QEC33_11_7.stabilizer_full_rank`
- `QEC33_11_7.dual_min_distance_ge_seven`
- `QEC33_11_7.logical_min_distance_ge_seven`
- `QEC33_11_7.witness_exact_distance_seven`
- `QEC33_11_7.quantum_code_33_11_7_parameters`

## References

1. **A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane (1998)**, *Quantum Error Correction via Codes over GF(4)*, IEEE Trans. Inform. Theory 44 (1998), 1369-1387.
2. **Markus Grassl**, *Bounds on the minimum distance of linear codes and quantum codes*, [`https://codetables.de`](https://codetables.de) (live benchmark table for binary quantum stabilizer codes; `[[33, 11, d]]_2` lower bound `d_LB = 6`, improved to `d = 7` here).

## Verification

- Lean toolchain: `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- Build: `lake build Challenge Solution` completes with 0 errors and 0 warnings in `Solution.lean`.
- Audit: `Solution.lean` does not import `Challenge.lean`, and contains 0 `sorry`, 0 `admit`, 0 `native_decide`, and 0 custom axioms.
- `#print axioms` on all six theorems returns exclusively `[propext, Classical.choice, Quot.sound]`.
