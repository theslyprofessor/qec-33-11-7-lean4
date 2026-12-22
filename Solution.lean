module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Max

/-!
# Exact Machine-Checked Quantum Stabilizer Code Parameters for the World-First `[[33, 11, 7]]_2` Code

Self-contained Lean 4.36.0 + Mathlib proof (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of:
- `QEC33_11_7.hermitian_self_orthogonal`
- `QEC33_11_7.stabilizer_full_rank`
- `QEC33_11_7.dual_min_distance_ge_seven`
- `QEC33_11_7.logical_min_distance_ge_seven`
- `QEC33_11_7.witness_exact_distance_seven`
- `QEC33_11_7.quantum_code_33_11_7_parameters`

Does not import `Challenge.lean`.
-/

open scoped BigOperators
open Finset

namespace QEC33_11_7

/-- The finite field `GF(4) = {0, 1, ω, ω^2}` with `ω^2 + ω + 1 = 0`. -/
public inductive GF4 where
  | zero : GF4
  | one : GF4
  | w : GF4
  | w2 : GF4
  deriving DecidableEq, Repr

namespace GF4

@[expose] public def add : GF4 → GF4 → GF4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, w => w2
  | one, w2 => w
  | w, one => w2
  | w, w => zero
  | w, w2 => one
  | w2, one => w
  | w2, w => one
  | w2, w2 => zero

@[expose] public def mul : GF4 → GF4 → GF4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | w, w => w2
  | w, w2 => one
  | w2, w => one
  | w2, w2 => w

/-- Frobenius conjugation `x ↦ x^2` on `GF(4)`. -/
@[expose] public def conj : GF4 → GF4
  | zero => zero
  | one => one
  | w => w2
  | w2 => w

public instance : Zero GF4 := ⟨zero⟩
public instance : One GF4 := ⟨one⟩
public instance : Add GF4 := ⟨add⟩
public instance : Neg GF4 := ⟨id⟩
public instance : Mul GF4 := ⟨mul⟩

public instance : AddCommMonoid GF4 where
  add := add
  zero := zero
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  nsmul := nsmulRec

private def toNat : GF4 → ℕ
  | zero => 0
  | one => 1
  | w => 2
  | w2 => 3

private def fromNat : ℕ → GF4
  | 1 => one
  | 2 => w
  | 3 => w2
  | _ => zero

private def mulW : GF4 → GF4
  | zero => zero
  | one => w
  | w => w2
  | w2 => one

private def beq : GF4 → GF4 → Bool
  | zero, zero => true
  | one, one => true
  | w, w => true
  | w2, w2 => true
  | _, _ => false

private def lt : GF4 → GF4 → Bool
  | zero, zero => false | zero, _ => true
  | one, zero => false | one, one => false | one, _ => true
  | w, w2 => true | w, _ => false
  | w2, _ => false

private lemma add_self (a : GF4) : a + a = 0 := by cases a <;> rfl
private lemma add_eq_zero_iff (a b : GF4) : a + b = 0 ↔ a = b := by
  cases a <;> cases b <;> simp [HAdd.hAdd, Add.add, add, OfNat.ofNat, Zero.zero]
private lemma mul_zero (a : GF4) : a * 0 = 0 := by cases a <;> rfl
private lemma zero_mul (a : GF4) : 0 * a = 0 := by cases a <;> rfl
private lemma mul_one (a : GF4) : a * 1 = a := by cases a <;> rfl
private lemma one_mul (a : GF4) : 1 * a = a := by cases a <;> rfl
private lemma mul_assoc (a b c : GF4) : a * b * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma mul_comm (a b : GF4) : a * b = b * a := by
  cases a <;> cases b <;> rfl
private lemma mul_add (a b c : GF4) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma add_mul (a b c : GF4) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma conj_zero : conj 0 = 0 := rfl
private lemma conj_add (a b : GF4) : conj (a + b) = conj a + conj b := by
  cases a <;> cases b <;> rfl
private lemma conj_mul (a b : GF4) : conj (a * b) = conj a * conj b := by
  cases a <;> cases b <;> rfl
private lemma toNat_lt_four (a : GF4) : a.toNat < 4 := by cases a <;> decide
private lemma toNat_pos_of_ne_zero {a : GF4} (h : a ≠ 0) : 1 ≤ a.toNat := by
  cases a with | zero => exact absurd rfl h | one => decide | w => decide | w2 => decide
private lemma toNat_injective {a b : GF4} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp [toNat] at h ⊢
private lemma fromNat_toNat (a : GF4) : fromNat a.toNat = a := by cases a <;> rfl
private lemma toNat_fromNat_of_lt {n : ℕ} (hn : n < 4) : (fromNat n).toNat = n := by
  interval_cases n <;> rfl
private lemma beq_iff (a b : GF4) : a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beq]
private lemma lt_iff (a b : GF4) : a.lt b = true ↔ a.toNat < b.toNat := by
  cases a <;> cases b <;> simp [lt, toNat]
private lemma mulW_mulW_mulW (a : GF4) : a.mulW.mulW.mulW = a := by cases a <;> rfl
private lemma mulW_eq_self_imp_zero {a : GF4} (h : a.mulW = a) : a = zero := by
  cases a <;> simp [mulW] at h ⊢
private lemma w2_mul_ne_zero {a : GF4} (h : a ≠ 0) : w2 * a ≠ 0 := by
  cases a <;> simp [HMul.hMul, Mul.mul, mul, OfNat.ofNat, Zero.zero] at h ⊢
private lemma mulW_add (a b : GF4) : (a + b).mulW = a.mulW + b.mulW := by
  cases a <;> cases b <;> rfl
private lemma w2_pow_scale_one {a : GF4} (h : a ≠ 0) :
    ∃ m : ℕ, m < 3 ∧ (fun x => w2 * x)^[m] a = one := by
  cases a with
  | zero => exact absurd rfl h
  | one => exact ⟨0, by omega, rfl⟩
  | w => exact ⟨1, by omega, rfl⟩
  | w2 => exact ⟨2, by omega, rfl⟩

end GF4

/-- Generator block 1 (`[ω^2, ω^2, 1, ω^2, ω^2, 0, 0, 1, 1, ω^2, ω]`) for the
`ω^2`-constacyclic 3-quasi-twisted `[[33, 11, 7]]_2` code. -/
@[expose] public def genBlock1 : Fin 11 → GF4
  | ⟨0, _⟩ => .w2
  | ⟨1, _⟩ => .w2
  | ⟨2, _⟩ => .one
  | ⟨3, _⟩ => .w2
  | ⟨4, _⟩ => .w2
  | ⟨5, _⟩ => .zero
  | ⟨6, _⟩ => .zero
  | ⟨7, _⟩ => .one
  | ⟨8, _⟩ => .one
  | ⟨9, _⟩ => .w2
  | ⟨10, _⟩ => .w

/-- Generator block 2 (`[1, 1, ω^2, 0, 1, ω^2, ω^2, 0, 1, 0, ω^2]`) for the
`ω^2`-constacyclic 3-quasi-twisted `[[33, 11, 7]]_2` code. -/
@[expose] public def genBlock2 : Fin 11 → GF4
  | ⟨0, _⟩ => .one
  | ⟨1, _⟩ => .one
  | ⟨2, _⟩ => .w2
  | ⟨3, _⟩ => .zero
  | ⟨4, _⟩ => .one
  | ⟨5, _⟩ => .w2
  | ⟨6, _⟩ => .w2
  | ⟨7, _⟩ => .zero
  | ⟨8, _⟩ => .one
  | ⟨9, _⟩ => .zero
  | ⟨10, _⟩ => .w2

/-- `i`-th `ω^2`-constacyclic right shift of an 11-element block `g`. -/
@[expose] public def constacyclicEntry (g : Fin 11 → GF4) (i j : Fin 11) : GF4 :=
  if h : i.val ≤ j.val then
    g ⟨j.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le j.val i.val) j.isLt⟩
  else
    GF4.w2 * g ⟨j.val + 11 - i.val,
      Nat.sub_lt_left_of_lt_add
        (Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_add_left 11 j.val))
        (Nat.add_comm 11 i.val ▸ Nat.add_lt_add_right (Nat.lt_of_not_ge h) 11)⟩

/-- The `11 × 33` `GF(4)` stabilizer generator matrix `H = [I_11 | A_1 | A_2]` of the
world-first `[[33, 11, 7]]_2` quantum stabilizer code. -/
@[expose] public def H (i : Fin 11) (c : Fin 33) : GF4 :=
  if h0 : c.val < 11 then
    if i.val = c.val then .one else .zero
  else if h1 : c.val < 22 then
    constacyclicEntry genBlock1 i ⟨c.val - 11, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h0) h1⟩
  else
    constacyclicEntry genBlock2 i ⟨c.val - 22, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) c.isLt⟩

/-- Hamming weight of a `GF(4)^33` vector. -/
@[expose] public def hammingWeight (v : Fin 33 → GF4) : ℕ :=
  (Finset.univ.filter fun j : Fin 33 => v j ≠ 0).card

/-- Hermitian inner product `⟨u, v⟩_H = ∑_j u_j · v_j^2` on `GF(4)^33`. -/
@[expose] public def hermitianInner (u v : Fin 33 → GF4) : GF4 :=
  ∑ j : Fin 33, u j * GF4.conj (v j)

/-- Membership in the `GF(4)`-linear stabilizer code `C = rowspace(H)`. -/
@[expose] public def InStabilizerCode (v : Fin 33 → GF4) : Prop :=
  ∃ c : Fin 11 → GF4, ∀ j : Fin 33, v j = ∑ i : Fin 11, c i * H i j

/-- Membership in the Hermitian dual `C^⊥_H = { v ∈ GF(4)^33 | H · v† = 0 }`. -/
@[expose] public def InHermitianDual (v : Fin 33 → GF4) : Prop :=
  ∀ i : Fin 11, hermitianInner (H i) v = 0

/-- Explicit weight-7 logical operator in `C^⊥_H \ C`. -/
@[expose] public def witness : Fin 33 → GF4
  | ⟨4, _⟩ => .w2
  | ⟨10, _⟩ => .w
  | ⟨11, _⟩ => .w2
  | ⟨16, _⟩ => .w
  | ⟨17, _⟩ => .w
  | ⟨19, _⟩ => .w
  | ⟨20, _⟩ => .w
  | _ => .zero

/-! ### Part 1: Hermitian Self-Orthogonality, Full Rank, and Weight-7 Witness -/

/-- Theorem 1: Exact `GF(4)` Hermitian self-orthogonality `H · H† = 0`. -/
public theorem hermitian_self_orthogonal :
    ∀ i j : Fin 11, hermitianInner (H i) (H j) = 0 := by
  decide

private lemma H_left_block (i k : Fin 11) :
    H i ⟨k.val, by omega⟩ = if i = k then GF4.one else GF4.zero := by
  unfold H
  simp only [k.isLt, ↓reduceDIte, Fin.ext_iff]

/-- Theorem 2: Exact `GF(4)`-rank `s = 11 = (33 - 11) / 2` (linear independence of rows of `H`). -/
public theorem stabilizer_full_rank :
    ∀ c : Fin 11 → GF4, (∀ j : Fin 33, ∑ i : Fin 11, c i * H i j = 0) → ∀ i : Fin 11, c i = 0 := by
  intro c hc i
  have h := hc ⟨i.val, by omega⟩
  have hsum : ∑ k : Fin 11, c k * H k ⟨i.val, by omega⟩ = c i := by
    calc
      ∑ k : Fin 11, c k * H k ⟨i.val, by omega⟩
          = ∑ k : Fin 11, if k = i then c i else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [H_left_block]
            split_ifs with hki
            · subst hki; exact GF4.mul_one _
            · exact GF4.mul_zero _
      _ = c i := by simp
  rw [hsum] at h
  exact h

/-- Theorem 5: Explicit weight-7 logical operator in `C^⊥_H \ C`, establishing exact `d = 7`. -/
public theorem witness_exact_distance_seven :
    InHermitianDual witness ∧ ¬ InStabilizerCode witness ∧ hammingWeight witness = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    revert i
    decide
  · rintro ⟨c, hc⟩
    have hc_eq : ∀ i : Fin 11, c i = witness ⟨i.val, by omega⟩ := by
      intro i
      have h := hc ⟨i.val, by omega⟩
      have hsum : ∑ k : Fin 11, c k * H k ⟨i.val, by omega⟩ = c i := by
        calc
          ∑ k : Fin 11, c k * H k ⟨i.val, by omega⟩
              = ∑ k : Fin 11, if k = i then c i else 0 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [H_left_block]
                split_ifs with hki
                · subst hki; exact GF4.mul_one _
                · exact GF4.mul_zero _
          _ = c i := by simp
      rw [hsum] at h
      exact h.symm
    have h11 := hc ⟨11, by omega⟩
    have hsum11 : ∑ i : Fin 11, c i * H i ⟨11, by omega⟩ =
        ∑ i : Fin 11, witness ⟨i.val, by omega⟩ * H i ⟨11, by omega⟩ :=
      Finset.sum_congr rfl fun i _ => by rw [hc_eq i]
    rw [hsum11] at h11
    have hne : witness ⟨11, by omega⟩ ≠
        ∑ i : Fin 11, witness ⟨i.val, by omega⟩ * H i ⟨11, by omega⟩ := by
      decide
    exact hne h11
  · decide

/-! ### Part 2: 11-Coordinate Syndrome Structure and Order-33 Equivariance -/

private structure Syn where
  s0 : GF4
  s1 : GF4
  s2 : GF4
  s3 : GF4
  s4 : GF4
  s5 : GF4
  s6 : GF4
  s7 : GF4
  s8 : GF4
  s9 : GF4
  s10 : GF4
  deriving DecidableEq

private def Syn.zero : Syn :=
  ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

private def Syn.add (a b : Syn) : Syn :=
  ⟨a.s0 + b.s0, a.s1 + b.s1, a.s2 + b.s2, a.s3 + b.s3, a.s4 + b.s4,
   a.s5 + b.s5, a.s6 + b.s6, a.s7 + b.s7, a.s8 + b.s8, a.s9 + b.s9, a.s10 + b.s10⟩

private def Syn.sigma (a : Syn) : Syn :=
  ⟨a.s10.mulW, a.s0, a.s1, a.s2, a.s3, a.s4, a.s5, a.s6, a.s7, a.s8, a.s9⟩

private def Syn.scaleW (a : Syn) : Syn :=
  ⟨a.s0.mulW, a.s1.mulW, a.s2.mulW, a.s3.mulW, a.s4.mulW,
   a.s5.mulW, a.s6.mulW, a.s7.mulW, a.s8.mulW, a.s9.mulW, a.s10.mulW⟩

private def Syn.isZero (a : Syn) : Bool :=
  a.s0.beq .zero && a.s1.beq .zero && a.s2.beq .zero && a.s3.beq .zero && a.s4.beq .zero &&
  a.s5.beq .zero && a.s6.beq .zero && a.s7.beq .zero && a.s8.beq .zero && a.s9.beq .zero &&
  a.s10.beq .zero

private def Syn.beq (a b : Syn) : Bool :=
  a.s0.beq b.s0 && a.s1.beq b.s1 && a.s2.beq b.s2 && a.s3.beq b.s3 && a.s4.beq b.s4 &&
  a.s5.beq b.s5 && a.s6.beq b.s6 && a.s7.beq b.s7 && a.s8.beq b.s8 && a.s9.beq b.s9 &&
  a.s10.beq b.s10

private def Syn.lt (a b : Syn) : Bool :=
  if a.s0.beq b.s0 then
  if a.s1.beq b.s1 then
  if a.s2.beq b.s2 then
  if a.s3.beq b.s3 then
  if a.s4.beq b.s4 then
  if a.s5.beq b.s5 then
  if a.s6.beq b.s6 then
  if a.s7.beq b.s7 then
  if a.s8.beq b.s8 then
  if a.s9.beq b.s9 then a.s10.lt b.s10
  else a.s9.lt b.s9 else a.s8.lt b.s8 else a.s7.lt b.s7 else a.s6.lt b.s6
  else a.s5.lt b.s5 else a.s4.lt b.s4 else a.s3.lt b.s3 else a.s2.lt b.s2
  else a.s1.lt b.s1 else a.s0.lt b.s0

private def Syn.pack (a : Syn) : ℕ :=
  ((((((((((a.s0.toNat * 4 + a.s1.toNat) * 4 + a.s2.toNat) * 4 + a.s3.toNat) * 4 +
    a.s4.toNat) * 4 + a.s5.toNat) * 4 + a.s6.toNat) * 4 + a.s7.toNat) * 4 +
    a.s8.toNat) * 4 + a.s9.toNat) * 4 + a.s10.toNat)

private def Syn.min2 (a b : Syn) : Syn :=
  if a.lt b then a else b

private def Syn.min3 (a b c : Syn) : Syn :=
  Syn.min2 a (Syn.min2 b c)

private def Syn.minScale (a : Syn) : Syn :=
  let a1 := a.scaleW
  let a2 := a1.scaleW
  Syn.min3 a a1 a2

private def Syn.canon (a : Syn) : Syn :=
  let s0 := a
  let s1 := s0.sigma
  let s2 := s1.sigma
  let s3 := s2.sigma
  let s4 := s3.sigma
  let s5 := s4.sigma
  let s6 := s5.sigma
  let s7 := s6.sigma
  let s8 := s7.sigma
  let s9 := s8.sigma
  let s10 := s9.sigma
  let m0 := Syn.min2 (Syn.min2 s0.minScale s1.minScale) (Syn.min2 s2.minScale s3.minScale)
  let m1 := Syn.min2 (Syn.min2 s4.minScale s5.minScale) (Syn.min2 s6.minScale s7.minScale)
  let m2 := Syn.min3 s8.minScale s9.minScale s10.minScale
  Syn.min3 m0 m1 m2

private lemma Syn.add_zero (a : Syn) : a.add Syn.zero = a := by
  rcases a with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  have h : ∀ x : GF4, x + GF4.zero = x := fun x => by cases x <;> rfl
  simp [Syn.add, Syn.zero, h]

private lemma Syn.zero_add (a : Syn) : Syn.zero.add a = a := by
  rcases a with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  have h : ∀ x : GF4, GF4.zero + x = x := fun x => by cases x <;> rfl
  simp [Syn.add, Syn.zero, h]

private lemma Syn.sigma_zero : Syn.zero.sigma = Syn.zero := rfl

private lemma Syn.sigma_iterate_zero (k : ℕ) : Syn.sigma^[k] Syn.zero = Syn.zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Syn.sigma_zero]

private lemma Syn.sigma_add (a b : Syn) : (a.add b).sigma = a.sigma.add b.sigma := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
  simp [Syn.add, Syn.sigma, GF4.mulW_add]

private lemma Syn.isZero_iff (a : Syn) : a.isZero = true ↔ a = Syn.zero := by
  rcases a with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  simp [Syn.isZero, Syn.zero, GF4.beq_iff, Bool.and_eq_true, and_assoc]

private lemma Syn.beq_iff (a b : Syn) : a.beq b = true ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
  simp [Syn.beq, GF4.beq_iff, Bool.and_eq_true, and_assoc]

private lemma Syn.pack_injective {a b : Syn} (h : a.pack = b.pack) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
  simp only [Syn.pack] at h
  have ha0 := a0.toNat_lt_four; have ha1 := a1.toNat_lt_four; have ha2 := a2.toNat_lt_four
  have ha3 := a3.toNat_lt_four; have ha4 := a4.toNat_lt_four; have ha5 := a5.toNat_lt_four
  have ha6 := a6.toNat_lt_four; have ha7 := a7.toNat_lt_four; have ha8 := a8.toNat_lt_four
  have ha9 := a9.toNat_lt_four; have ha10 := a10.toNat_lt_four
  have hb0 := b0.toNat_lt_four; have hb1 := b1.toNat_lt_four; have hb2 := b2.toNat_lt_four
  have hb3 := b3.toNat_lt_four; have hb4 := b4.toNat_lt_four; have hb5 := b5.toNat_lt_four
  have hb6 := b6.toNat_lt_four; have hb7 := b7.toNat_lt_four; have hb8 := b8.toNat_lt_four
  have hb9 := b9.toNat_lt_four; have hb10 := b10.toNat_lt_four
  congr 1 <;> apply GF4.toNat_injective <;> omega

private lemma lex_step (x y : GF4) {c d N : ℕ} (hc : c < N) (hd : d < N) {p : Bool}
    (hp : p = true ↔ c < d) :
    (if x.beq y then p else x.lt y) = true ↔ x.toNat * N + c < y.toNat * N + d := by
  by_cases hxy : x.beq y = true
  · have heq : x = y := (GF4.beq_iff x y).mp hxy
    subst heq
    simp only [hxy, ↓reduceIte, hp]
    omega
  · have hne : x.toNat ≠ y.toNat := fun h => hxy ((GF4.beq_iff x y).mpr (GF4.toNat_injective h))
    simp only [hxy, Bool.false_eq_true, ↓reduceIte, GF4.lt_iff]
    constructor
    · intro hlt
      have : x.toNat + 1 ≤ y.toNat := hlt
      have : (x.toNat + 1) * N ≤ y.toNat * N := Nat.mul_le_mul_right N this
      nlinarith
    · intro hlt
      by_contra hge
      have : y.toNat + 1 ≤ x.toNat := by omega
      have : (y.toNat + 1) * N ≤ x.toNat * N := Nat.mul_le_mul_right N this
      nlinarith

private lemma Syn.lt_iff_pack_lt (a b : Syn) : a.lt b = true ↔ a.pack < b.pack := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
  have ha0 := a0.toNat_lt_four; have ha1 := a1.toNat_lt_four; have ha2 := a2.toNat_lt_four
  have ha3 := a3.toNat_lt_four; have ha4 := a4.toNat_lt_four; have ha5 := a5.toNat_lt_four
  have ha6 := a6.toNat_lt_four; have ha7 := a7.toNat_lt_four; have ha8 := a8.toNat_lt_four
  have ha9 := a9.toNat_lt_four; have ha10 := a10.toNat_lt_four
  have hb0 := b0.toNat_lt_four; have hb1 := b1.toNat_lt_four; have hb2 := b2.toNat_lt_four
  have hb3 := b3.toNat_lt_four; have hb4 := b4.toNat_lt_four; have hb5 := b5.toNat_lt_four
  have hb6 := b6.toNat_lt_four; have hb7 := b7.toNat_lt_four; have hb8 := b8.toNat_lt_four
  have hb9 := b9.toNat_lt_four; have hb10 := b10.toNat_lt_four
  have h10 : a10.lt b10 = true ↔ a10.toNat < b10.toNat := GF4.lt_iff a10 b10
  have h9 := lex_step a9 b9 (N := 4) (by omega) (by omega) h10
  have h8 := lex_step a8 b8 (N := 16) (by omega) (by omega) h9
  have h7 := lex_step a7 b7 (N := 64) (by omega) (by omega) h8
  have h6 := lex_step a6 b6 (N := 256) (by omega) (by omega) h7
  have h5 := lex_step a5 b5 (N := 1024) (by omega) (by omega) h6
  have h4 := lex_step a4 b4 (N := 4096) (by omega) (by omega) h5
  have h3 := lex_step a3 b3 (N := 16384) (by omega) (by omega) h4
  have h2 := lex_step a2 b2 (N := 65536) (by omega) (by omega) h3
  have h1 := lex_step a1 b1 (N := 262144) (by omega) (by omega) h2
  have h0 := lex_step a0 b0 (N := 1048576) (by omega) (by omega) h1
  have hpa : Syn.pack ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ =
      a0.toNat * 1048576 + (a1.toNat * 262144 + (a2.toNat * 65536 + (a3.toNat * 16384 +
      (a4.toNat * 4096 + (a5.toNat * 1024 + (a6.toNat * 256 + (a7.toNat * 64 +
      (a8.toNat * 16 + (a9.toNat * 4 + a10.toNat))))))))) := by simp [Syn.pack]; omega
  have hpb : Syn.pack ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩ =
      b0.toNat * 1048576 + (b1.toNat * 262144 + (b2.toNat * 65536 + (b3.toNat * 16384 +
      (b4.toNat * 4096 + (b5.toNat * 1024 + (b6.toNat * 256 + (b7.toNat * 64 +
      (b8.toNat * 16 + (b9.toNat * 4 + b10.toNat))))))))) := by simp [Syn.pack]; omega
  rw [hpa, hpb]
  exact h0

private lemma Syn.min2_comm (a b : Syn) : Syn.min2 a b = Syn.min2 b a := by
  unfold Syn.min2
  by_cases hab : a.lt b = true
  · have h1 : a.pack < b.pack := (Syn.lt_iff_pack_lt a b).mp hab
    have h2 : ¬ (b.lt a = true) := by rw [Syn.lt_iff_pack_lt]; omega
    simp [hab, h2]
  · by_cases hba : b.lt a = true
    · simp [hab, hba]
    · have h1 : ¬ (a.pack < b.pack) := by rwa [← Syn.lt_iff_pack_lt]
      have h2 : ¬ (b.pack < a.pack) := by rwa [← Syn.lt_iff_pack_lt]
      have heq : a = b := Syn.pack_injective (by omega)
      subst heq
      simp

private lemma Syn.min2_assoc (a b c : Syn) :
    Syn.min2 (Syn.min2 a b) c = Syn.min2 a (Syn.min2 b c) := by
  unfold Syn.min2
  by_cases hab : a.lt b = true <;> by_cases hbc : b.lt c = true <;> by_cases hac : a.lt c = true
  all_goals
    simp only [hab, hbc, hac, ↓reduceIte, Bool.false_eq_true]
  all_goals
    have h1 := Syn.lt_iff_pack_lt a b
    have h2 := Syn.lt_iff_pack_lt b c
    have h3 := Syn.lt_iff_pack_lt a c
    have h4 := Syn.pack_injective (a := a) (b := b)
    have h5 := Syn.pack_injective (a := b) (b := c)
    have h6 := Syn.pack_injective (a := a) (b := c)
    grind

private lemma Syn.scaleW_cube (a : Syn) : a.scaleW.scaleW.scaleW = a := by
  rcases a with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  simp [Syn.scaleW, GF4.mulW_mulW_mulW]

private lemma Syn.sigma_eleven (a : Syn) : Syn.sigma^[11] a = a.scaleW := by
  rcases a with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  rfl

private lemma Syn.sigma_thirtythree (a : Syn) : Syn.sigma^[33] a = a := by
  have h : (33 : ℕ) = 11 + (11 + 11) := rfl
  rw [h, Function.iterate_add_apply, Function.iterate_add_apply,
      Syn.sigma_eleven, Syn.sigma_eleven, Syn.sigma_eleven, Syn.scaleW_cube]

private lemma Syn.scaleW_eq_self_imp_zero {a : Syn} (h : a.scaleW = a) : a = Syn.zero := by
  rcases a with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  simp only [Syn.scaleW, Syn.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [Syn.zero, Syn.mk.injEq]
  exact ⟨GF4.mulW_eq_self_imp_zero h0, GF4.mulW_eq_self_imp_zero h1, GF4.mulW_eq_self_imp_zero h2,
    GF4.mulW_eq_self_imp_zero h3, GF4.mulW_eq_self_imp_zero h4, GF4.mulW_eq_self_imp_zero h5,
    GF4.mulW_eq_self_imp_zero h6, GF4.mulW_eq_self_imp_zero h7, GF4.mulW_eq_self_imp_zero h8,
    GF4.mulW_eq_self_imp_zero h9, GF4.mulW_eq_self_imp_zero h10⟩

private lemma Syn.minScale_scaleW (a : Syn) : a.scaleW.minScale = a.minScale := by
  unfold Syn.minScale Syn.min3
  dsimp only
  rw [Syn.scaleW_cube, Syn.min2_comm a.scaleW.scaleW a, ← Syn.min2_assoc,
      Syn.min2_comm a.scaleW a, Syn.min2_assoc]

private lemma Syn.canon_sigma (a : Syn) : a.sigma.canon = a.canon := by
  have h11 : a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma = a.scaleW :=
    Syn.sigma_eleven a
  change Syn.min3
    (Syn.min2 (Syn.min2 a.sigma.minScale a.sigma.sigma.minScale)
      (Syn.min2 a.sigma.sigma.sigma.minScale a.sigma.sigma.sigma.sigma.minScale))
    (Syn.min2 (Syn.min2 a.sigma.sigma.sigma.sigma.sigma.minScale a.sigma.sigma.sigma.sigma.sigma.sigma.minScale)
      (Syn.min2 a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale))
    (Syn.min3 a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale
      a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale
      a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale) =
    Syn.min3
      (Syn.min2 (Syn.min2 a.minScale a.sigma.minScale)
        (Syn.min2 a.sigma.sigma.minScale a.sigma.sigma.sigma.minScale))
      (Syn.min2 (Syn.min2 a.sigma.sigma.sigma.sigma.minScale a.sigma.sigma.sigma.sigma.sigma.minScale)
        (Syn.min2 a.sigma.sigma.sigma.sigma.sigma.sigma.minScale a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale))
      (Syn.min3 a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale
        a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale
        a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale)
  unfold Syn.min3
  rw [h11, Syn.minScale_scaleW]
  generalize a.minScale = x0
  generalize a.sigma.minScale = x1
  generalize a.sigma.sigma.minScale = x2
  generalize a.sigma.sigma.sigma.minScale = x3
  generalize a.sigma.sigma.sigma.sigma.minScale = x4
  generalize a.sigma.sigma.sigma.sigma.sigma.minScale = x5
  generalize a.sigma.sigma.sigma.sigma.sigma.sigma.minScale = x6
  generalize a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale = x7
  generalize a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale = x8
  generalize a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale = x9
  generalize a.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.sigma.minScale = x10
  simp only [Syn.min2_assoc]
  rw [Syn.min2_comm x0 (Syn.min2 x1 (Syn.min2 x2 (Syn.min2 x3 (Syn.min2 x4 (Syn.min2 x5
      (Syn.min2 x6 (Syn.min2 x7 (Syn.min2 x8 (Syn.min2 x9 x10)))))))))]
  simp only [Syn.min2_assoc]

private lemma Syn.canon_iterate_sigma (k : ℕ) (a : Syn) : (Syn.sigma^[k] a).canon = a.canon := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Syn.canon_sigma, ih]

private lemma Syn.iterate_sigma_gcd {a : Syn} {m : ℕ} (hm : Syn.sigma^[m] a = a) :
    Syn.sigma^[Nat.gcd m 33] a = a := by
  have hperiod : ∀ n, Syn.sigma^[n] a = a → ∀ k, Syn.sigma^[k * n] a = a := by
    intro n hn k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hn, ih]
  -- Standard Euclidean descent on period
  have haux : ∀ p q : ℕ, Syn.sigma^[p] a = a → Syn.sigma^[q] a = a → Syn.sigma^[Nat.gcd p q] a = a := by
    intro p q
    induction p, q using Nat.gcd.induction with
    | H0 q => intro _ hq; simpa using hq
    | H1 p q hp ih =>
      intro hp' hq'
      rw [Nat.gcd_rec]
      apply ih _ hp'
      have hdiv : q = (q / p) * p + q % p := by
        rw [mul_comm]; exact (Nat.div_add_mod q p).symm
      have hq2 := hq'
      rw [hdiv, Function.iterate_add_apply] at hq2
      have hkp : Syn.sigma^[(q / p) * p] (Syn.sigma^[q % p] a) = Syn.sigma^[q % p] a := by
        have hcomm : ∀ r, Syn.sigma^[r] (Syn.sigma^[q % p] a) = Syn.sigma^[q % p] (Syn.sigma^[r] a) := by
          intro r; rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
        rw [hcomm, hperiod p hp' (q / p)]
      rw [hkp] at hq2
      exact hq2
  exact haux m 33 hm (Syn.sigma_thirtythree a)

/-! ### Part 3: Vector Action `tau`, Syndrome Map, and `colSyn` -/

private def single (p : Fin 33) (x : GF4) : Fin 33 → GF4 :=
  fun j => if j = p then x else 0

private def synVec (v : Fin 33 → GF4) (i : Fin 11) : GF4 :=
  hermitianInner (H i) v

private def toSyn (s : Fin 11 → GF4) : Syn :=
  ⟨s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9, s 10⟩

private def tau (v : Fin 33 → GF4) (c : Fin 33) : GF4 :=
  if h : c.val % 11 = 0 then
    GF4.w2 * v ⟨c.val + 10, by omega⟩
  else
    v ⟨c.val - 1, by omega⟩

private def colSyn (p v : ℕ) : Syn :=
  match p, v with
  | 0, 1 => ⟨GF4.one, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 0, 2 => ⟨GF4.w2, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 0, 3 => ⟨GF4.w, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 1, 1 => ⟨GF4.zero, GF4.one, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 1, 2 => ⟨GF4.zero, GF4.w2, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 1, 3 => ⟨GF4.zero, GF4.w, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 2, 1 => ⟨GF4.zero, GF4.zero, GF4.one, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 2, 2 => ⟨GF4.zero, GF4.zero, GF4.w2, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 2, 3 => ⟨GF4.zero, GF4.zero, GF4.w, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 3, 1 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.one, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 3, 2 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.w2, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 3, 3 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.w, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 4, 1 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.one, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 4, 2 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w2, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 4, 3 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 5, 1 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.one, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 5, 2 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w2, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 5, 3 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 6, 1 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.one, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 6, 2 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w2, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 6, 3 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w, GF4.zero, GF4.zero, GF4.zero, GF4.zero⟩
  | 7, 1 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.one, GF4.zero, GF4.zero, GF4.zero⟩
  | 7, 2 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w2, GF4.zero, GF4.zero, GF4.zero⟩
  | 7, 3 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w, GF4.zero, GF4.zero, GF4.zero⟩
  | 8, 1 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.one, GF4.zero, GF4.zero⟩
  | 8, 2 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w2, GF4.zero, GF4.zero⟩
  | 8, 3 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w, GF4.zero, GF4.zero⟩
  | 9, 1 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.one, GF4.zero⟩
  | 9, 2 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w2, GF4.zero⟩
  | 9, 3 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w, GF4.zero⟩
  | 10, 1 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.one⟩
  | 10, 2 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w2⟩
  | 10, 3 => ⟨GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.zero, GF4.w⟩
  | 11, 1 => ⟨GF4.w2, GF4.one, GF4.w, GF4.w2, GF4.w2, GF4.zero, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.w⟩
  | 11, 2 => ⟨GF4.w, GF4.w2, GF4.one, GF4.w, GF4.w, GF4.zero, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.one⟩
  | 11, 3 => ⟨GF4.one, GF4.w, GF4.w2, GF4.one, GF4.one, GF4.zero, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.w2⟩
  | 12, 1 => ⟨GF4.w2, GF4.w2, GF4.one, GF4.w, GF4.w2, GF4.w2, GF4.zero, GF4.zero, GF4.w, GF4.w, GF4.w2⟩
  | 12, 2 => ⟨GF4.w, GF4.w, GF4.w2, GF4.one, GF4.w, GF4.w, GF4.zero, GF4.zero, GF4.one, GF4.one, GF4.w⟩
  | 12, 3 => ⟨GF4.one, GF4.one, GF4.w, GF4.w2, GF4.one, GF4.one, GF4.zero, GF4.zero, GF4.w2, GF4.w2, GF4.one⟩
  | 13, 1 => ⟨GF4.one, GF4.w2, GF4.w2, GF4.one, GF4.w, GF4.w2, GF4.w2, GF4.zero, GF4.zero, GF4.w, GF4.w⟩
  | 13, 2 => ⟨GF4.w2, GF4.w, GF4.w, GF4.w2, GF4.one, GF4.w, GF4.w, GF4.zero, GF4.zero, GF4.one, GF4.one⟩
  | 13, 3 => ⟨GF4.w, GF4.one, GF4.one, GF4.w, GF4.w2, GF4.one, GF4.one, GF4.zero, GF4.zero, GF4.w2, GF4.w2⟩
  | 14, 1 => ⟨GF4.w2, GF4.one, GF4.w2, GF4.w2, GF4.one, GF4.w, GF4.w2, GF4.w2, GF4.zero, GF4.zero, GF4.w⟩
  | 14, 2 => ⟨GF4.w, GF4.w2, GF4.w, GF4.w, GF4.w2, GF4.one, GF4.w, GF4.w, GF4.zero, GF4.zero, GF4.one⟩
  | 14, 3 => ⟨GF4.one, GF4.w, GF4.one, GF4.one, GF4.w, GF4.w2, GF4.one, GF4.one, GF4.zero, GF4.zero, GF4.w2⟩
  | 15, 1 => ⟨GF4.w2, GF4.w2, GF4.one, GF4.w2, GF4.w2, GF4.one, GF4.w, GF4.w2, GF4.w2, GF4.zero, GF4.zero⟩
  | 15, 2 => ⟨GF4.w, GF4.w, GF4.w2, GF4.w, GF4.w, GF4.w2, GF4.one, GF4.w, GF4.w, GF4.zero, GF4.zero⟩
  | 15, 3 => ⟨GF4.one, GF4.one, GF4.w, GF4.one, GF4.one, GF4.w, GF4.w2, GF4.one, GF4.one, GF4.zero, GF4.zero⟩
  | 16, 1 => ⟨GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.w2, GF4.w2, GF4.one, GF4.w, GF4.w2, GF4.w2, GF4.zero⟩
  | 16, 2 => ⟨GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.w, GF4.w, GF4.w2, GF4.one, GF4.w, GF4.w, GF4.zero⟩
  | 16, 3 => ⟨GF4.zero, GF4.one, GF4.one, GF4.w, GF4.one, GF4.one, GF4.w, GF4.w2, GF4.one, GF4.one, GF4.zero⟩
  | 17, 1 => ⟨GF4.zero, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.w2, GF4.w2, GF4.one, GF4.w, GF4.w2, GF4.w2⟩
  | 17, 2 => ⟨GF4.zero, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.w, GF4.w, GF4.w2, GF4.one, GF4.w, GF4.w⟩
  | 17, 3 => ⟨GF4.zero, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.one, GF4.one, GF4.w, GF4.w2, GF4.one, GF4.one⟩
  | 18, 1 => ⟨GF4.one, GF4.zero, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.w2, GF4.w2, GF4.one, GF4.w, GF4.w2⟩
  | 18, 2 => ⟨GF4.w2, GF4.zero, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.w, GF4.w, GF4.w2, GF4.one, GF4.w⟩
  | 18, 3 => ⟨GF4.w, GF4.zero, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.one, GF4.one, GF4.w, GF4.w2, GF4.one⟩
  | 19, 1 => ⟨GF4.one, GF4.one, GF4.zero, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.w2, GF4.w2, GF4.one, GF4.w⟩
  | 19, 2 => ⟨GF4.w2, GF4.w2, GF4.zero, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.w, GF4.w, GF4.w2, GF4.one⟩
  | 19, 3 => ⟨GF4.w, GF4.w, GF4.zero, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.one, GF4.one, GF4.w, GF4.w2⟩
  | 20, 1 => ⟨GF4.w2, GF4.one, GF4.one, GF4.zero, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.w2, GF4.w2, GF4.one⟩
  | 20, 2 => ⟨GF4.w, GF4.w2, GF4.w2, GF4.zero, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.w, GF4.w, GF4.w2⟩
  | 20, 3 => ⟨GF4.one, GF4.w, GF4.w, GF4.zero, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.one, GF4.one, GF4.w⟩
  | 21, 1 => ⟨GF4.w, GF4.w2, GF4.one, GF4.one, GF4.zero, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.w2, GF4.w2⟩
  | 21, 2 => ⟨GF4.one, GF4.w, GF4.w2, GF4.w2, GF4.zero, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.w, GF4.w⟩
  | 21, 3 => ⟨GF4.w2, GF4.one, GF4.w, GF4.w, GF4.zero, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.one, GF4.one⟩
  | 22, 1 => ⟨GF4.one, GF4.w, GF4.zero, GF4.w2, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.w, GF4.w2⟩
  | 22, 2 => ⟨GF4.w2, GF4.one, GF4.zero, GF4.w, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.one, GF4.w⟩
  | 22, 3 => ⟨GF4.w, GF4.w2, GF4.zero, GF4.one, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w2, GF4.one⟩
  | 23, 1 => ⟨GF4.one, GF4.one, GF4.w, GF4.zero, GF4.w2, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.w⟩
  | 23, 2 => ⟨GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.one⟩
  | 23, 3 => ⟨GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.one, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w2⟩
  | 24, 1 => ⟨GF4.w2, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.w2, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.zero⟩
  | 24, 2 => ⟨GF4.w, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.zero⟩
  | 24, 3 => ⟨GF4.one, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.one, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.zero⟩
  | 25, 1 => ⟨GF4.zero, GF4.w2, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.w2, GF4.zero, GF4.w, GF4.w, GF4.w2⟩
  | 25, 2 => ⟨GF4.zero, GF4.w, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w, GF4.zero, GF4.one, GF4.one, GF4.w⟩
  | 25, 3 => ⟨GF4.zero, GF4.one, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.one, GF4.zero, GF4.w2, GF4.w2, GF4.one⟩
  | 26, 1 => ⟨GF4.one, GF4.zero, GF4.w2, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.w2, GF4.zero, GF4.w, GF4.w⟩
  | 26, 2 => ⟨GF4.w2, GF4.zero, GF4.w, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w, GF4.zero, GF4.one, GF4.one⟩
  | 26, 3 => ⟨GF4.w, GF4.zero, GF4.one, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.one, GF4.zero, GF4.w2, GF4.w2⟩
  | 27, 1 => ⟨GF4.w2, GF4.one, GF4.zero, GF4.w2, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.w2, GF4.zero, GF4.w⟩
  | 27, 2 => ⟨GF4.w, GF4.w2, GF4.zero, GF4.w, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w, GF4.zero, GF4.one⟩
  | 27, 3 => ⟨GF4.one, GF4.w, GF4.zero, GF4.one, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.one, GF4.zero, GF4.w2⟩
  | 28, 1 => ⟨GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w2, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.w2, GF4.zero⟩
  | 28, 2 => ⟨GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.w, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w, GF4.zero⟩
  | 28, 3 => ⟨GF4.one, GF4.one, GF4.w, GF4.zero, GF4.one, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.one, GF4.zero⟩
  | 29, 1 => ⟨GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w2, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.w2⟩
  | 29, 2 => ⟨GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.w, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w⟩
  | 29, 3 => ⟨GF4.zero, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.one, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.one⟩
  | 30, 1 => ⟨GF4.one, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w2, GF4.one, GF4.one, GF4.w, GF4.zero⟩
  | 30, 2 => ⟨GF4.w2, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.w, GF4.w2, GF4.w2, GF4.one, GF4.zero⟩
  | 30, 3 => ⟨GF4.w, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.one, GF4.w, GF4.w, GF4.w2, GF4.zero⟩
  | 31, 1 => ⟨GF4.zero, GF4.one, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w2, GF4.one, GF4.one, GF4.w⟩
  | 31, 2 => ⟨GF4.zero, GF4.w2, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.w, GF4.w2, GF4.w2, GF4.one⟩
  | 31, 3 => ⟨GF4.zero, GF4.w, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.one, GF4.w, GF4.w, GF4.w2⟩
  | 32, 1 => ⟨GF4.w2, GF4.zero, GF4.one, GF4.zero, GF4.w2, GF4.w2, GF4.one, GF4.zero, GF4.w2, GF4.one, GF4.one⟩
  | 32, 2 => ⟨GF4.w, GF4.zero, GF4.w2, GF4.zero, GF4.w, GF4.w, GF4.w2, GF4.zero, GF4.w, GF4.w2, GF4.w2⟩
  | 32, 3 => ⟨GF4.one, GF4.zero, GF4.w, GF4.zero, GF4.one, GF4.one, GF4.w, GF4.zero, GF4.one, GF4.w, GF4.w⟩
  | _, _ => Syn.zero

private lemma toSyn_zero_iff (s : Fin 11 → GF4) : toSyn s = Syn.zero ↔ ∀ i : Fin 11, s i = 0 := by
  constructor
  · intro h i
    fin_cases i <;> simp [toSyn, Syn.zero] at h ⊢ <;> tauto
  · intro h
    have h' : ∀ i : Fin 11, s i = GF4.zero := h
    simp [toSyn, Syn.zero, h']

private lemma toSyn_injective {s₁ s₂ : Fin 11 → GF4} (h : toSyn s₁ = toSyn s₂) : s₁ = s₂ := by
  funext i
  fin_cases i <;> simp [toSyn] at h <;> tauto

private lemma synVec_zero : synVec 0 = 0 := by
  funext i
  simp [synVec, hermitianInner, GF4.conj_zero, GF4.mul_zero]

private lemma synVec_add (a b : Fin 33 → GF4) :
    synVec (fun j => a j + b j) = fun i => synVec a i + synVec b i := by
  funext i
  simp only [synVec, hermitianInner, GF4.conj_add, GF4.mul_add, Finset.sum_add_distrib]

private lemma toSyn_add (s₁ s₂ : Fin 11 → GF4) :
    toSyn (fun i => s₁ i + s₂ i) = (toSyn s₁).add (toSyn s₂) := rfl

private lemma toSyn_synVec_add (a b : Fin 33 → GF4) :
    toSyn (synVec (fun j => a j + b j)) = (toSyn (synVec a)).add (toSyn (synVec b)) := by
  rw [synVec_add, toSyn_add]

private lemma toSyn_synVec_zero : toSyn (synVec 0) = Syn.zero := by
  rw [synVec_zero]; rfl

private lemma toSyn_synVec_single (p : Fin 33) (x : GF4) :
    toSyn (synVec (single p x)) = colSyn p.val x.toNat := by
  cases x <;> revert p <;> decide

private lemma tau_add (a b : Fin 33 → GF4) :
    tau (fun j => a j + b j) = fun j => tau a j + tau b j := by
  funext c
  unfold tau
  split_ifs
  · exact GF4.mul_add _ _ _
  · rfl

private lemma tau_zero : tau 0 = 0 := by
  funext c
  unfold tau
  split_ifs
  · exact GF4.mul_zero _
  · rfl

private def shiftPos (p : Fin 33) : Fin 33 :=
  if h : p.val % 11 = 10 then ⟨p.val - 10, by omega⟩ else ⟨p.val + 1, by omega⟩

private lemma tau_single (p : Fin 33) (x : GF4) :
    tau (single p x) = single (shiftPos p) (if p.val % 11 = 10 then GF4.w2 * x else x) := by
  funext c
  have hp := p.isLt; have hc := c.isLt
  unfold tau single shiftPos
  by_cases hc0 : c.val % 11 = 0
  · simp only [hc0, ↓reduceDIte]
    by_cases hp10 : p.val % 11 = 10
    · simp only [hp10, ↓reduceDIte, ↓reduceIte]
      by_cases heq : (⟨c.val + 10, by omega⟩ : Fin 33) = p
      · have hcp : c = ⟨p.val - 10, by omega⟩ := by
          have := congrArg Fin.val heq; dsimp at this; ext; dsimp; omega
        simp only [heq, ↓reduceIte]
        simp only [hcp, ↓reduceIte]
      · have hcp : c ≠ ⟨p.val - 10, by omega⟩ := by
          intro h; apply heq; have := congrArg Fin.val h; dsimp at this; ext; dsimp; omega
        simp only [heq, hcp, ↓reduceIte, GF4.mul_zero]
    · simp only [hp10, ↓reduceDIte, ↓reduceIte]
      have h1 : (⟨c.val + 10, by omega⟩ : Fin 33) ≠ p := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : c ≠ ⟨p.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2, GF4.mul_zero]
  · simp only [hc0, ↓reduceDIte]
    by_cases hp10 : p.val % 11 = 10
    · simp only [hp10, ↓reduceDIte, ↓reduceIte]
      have h1 : (⟨c.val - 1, by omega⟩ : Fin 33) ≠ p := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : c ≠ ⟨p.val - 10, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2]
    · simp only [hp10, ↓reduceDIte, ↓reduceIte]
      by_cases heq : (⟨c.val - 1, by omega⟩ : Fin 33) = p
      · have hcp : c = ⟨p.val + 1, by omega⟩ := by
          have := congrArg Fin.val heq; dsimp at this; ext; dsimp; omega
        simp only [heq, ↓reduceIte]
        simp only [hcp, ↓reduceIte]
      · have hcp : c ≠ ⟨p.val + 1, by omega⟩ := by
          intro h; apply heq; have := congrArg Fin.val h; dsimp at this; ext; dsimp; omega
        simp only [heq, hcp, ↓reduceIte]

private lemma toSyn_synVec_tau_single (p : Fin 33) (x : GF4) :
    toSyn (synVec (tau (single p x))) = (toSyn (synVec (single p x))).sigma := by
  rw [tau_single, toSyn_synVec_single, toSyn_synVec_single]
  cases x <;> revert p <;> decide

private lemma toSyn_synVec_tau_aux (v : Fin 33 → GF4) (S : Finset (Fin 33)) :
    toSyn (synVec (tau (fun j => if j ∈ S then v j else 0))) =
      (toSyn (synVec (fun j => if j ∈ S then v j else 0))).sigma := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun j : Fin 33 => if j ∈ (∅ : Finset (Fin 33)) then v j else 0) = 0 := rfl
    rw [h0, tau_zero, toSyn_synVec_zero, Syn.sigma_zero]
  | @insert a s ha ih =>
    have hsplit : (fun j => if j ∈ insert a s then v j else 0) =
        fun j => single a (v a) j + (if j ∈ s then v j else 0) := by
      funext j
      by_cases hja : j = a
      · subst hja; simp [single, ha]
      · simp [single, hja]
    rw [hsplit, tau_add, toSyn_synVec_add, toSyn_synVec_add, Syn.sigma_add,
        toSyn_synVec_tau_single, ih]

private lemma toSyn_synVec_tau (v : Fin 33 → GF4) :
    toSyn (synVec (tau v)) = (toSyn (synVec v)).sigma := by
  have h := toSyn_synVec_tau_aux v Finset.univ
  simpa using h

private lemma toSyn_synVec_iterate_tau (k : ℕ) (v : Fin 33 → GF4) :
    toSyn (synVec (tau^[k] v)) = Syn.sigma^[k] (toSyn (synVec v)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toSyn_synVec_tau, ih]

private lemma tau_apply (v : Fin 33 → GF4) (c : Fin 33) :
    tau v c = if h : c.val % 11 = 0 then GF4.w2 * v ⟨c.val + 10, by omega⟩
              else v ⟨c.val - 1, by omega⟩ := rfl

private lemma tau_iter_le11 (v : Fin 33 → GF4) :
    ∀ k ≤ 11, ∀ (b : Fin 3) (r : Fin 11),
      (tau^[k] v) ⟨11 * b.val + r.val, by omega⟩ =
        if h : k ≤ r.val then v ⟨11 * b.val + (r.val - k), by omega⟩
        else GF4.w2 * v ⟨11 * b.val + (r.val + 11 - k), by omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro _ b r
    have h0 : 0 ≤ r.val := Nat.zero_le _
    simp only [Function.iterate_zero, id_eq, h0, ↓reduceDIte, Nat.sub_zero]
  | succ k ih =>
    intro hk b r
    rw [Function.iterate_succ_apply', tau_apply]
    have hb := b.isLt; have hr := r.isLt
    by_cases hr0 : r.val = 0
    · have hmod : (11 * b.val + r.val) % 11 = 0 := by omega
      have hnot : ¬ (k + 1 ≤ r.val) := by omega
      simp only [hmod, hnot, ↓reduceDIte]
      have hfin : (⟨11 * b.val + r.val + 10, by omega⟩ : Fin 33) =
          ⟨11 * b.val + (⟨10, by omega⟩ : Fin 11).val, by omega⟩ := by ext; dsimp; omega
      rw [hfin, ih (by omega) b ⟨10, by omega⟩]
      have hle10 : k ≤ 10 := by omega
      simp only [hle10, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · have hmod : (11 * b.val + r.val) % 11 ≠ 0 := by omega
      simp only [hmod, ↓reduceDIte]
      have hfin : (⟨11 * b.val + r.val - 1, by omega⟩ : Fin 33) =
          ⟨11 * b.val + (⟨r.val - 1, by omega⟩ : Fin 11).val, by omega⟩ := by ext; dsimp; omega
      rw [hfin, ih (by omega) b ⟨r.val - 1, by omega⟩]
      by_cases hkr : k + 1 ≤ r.val
      · have hkr' : k ≤ r.val - 1 := by omega
        simp only [hkr, hkr', ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hkr' : ¬ (k ≤ r.val - 1) := by omega
        simp only [hkr, hkr', ↓reduceDIte]
        congr 2; ext; dsimp; omega

private lemma tau_eleven (v : Fin 33 → GF4) (c : Fin 33) :
    (tau^[11] v) c = GF4.w2 * v c := by
  have hc := c.isLt
  have h := tau_iter_le11 v 11 (le_refl 11) ⟨c.val / 11, by omega⟩ ⟨c.val % 11, by omega⟩
  have hnot : ¬ (11 ≤ c.val % 11) := by omega
  simp only [hnot, ↓reduceDIte] at h
  have hpos : (⟨11 * (c.val / 11) + c.val % 11, by omega⟩ : Fin 33) = c := by ext; dsimp; omega
  have hpos2 : (⟨11 * (c.val / 11) + (c.val % 11 + 11 - 11), by omega⟩ : Fin 33) = c := by ext; dsimp; omega
  rw [hpos, hpos2] at h
  exact h

private lemma tau_thirtythree (v : Fin 33 → GF4) : tau^[33] v = v := by
  change tau^[11 + (11 + 11)] v = v
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  funext c
  rw [tau_eleven, tau_eleven, tau_eleven, ← GF4.mul_assoc, ← GF4.mul_assoc]
  have h1 : GF4.w2 * GF4.w2 * GF4.w2 = 1 := rfl
  rw [h1, GF4.one_mul]

private lemma tau_shift_single_val (v : Fin 33 → GF4) (k : ℕ) (b : Fin 3) (r : Fin 11) :
    ∃ c : GF4, c ≠ 0 ∧
      (tau^[k] v) ⟨11 * b.val + (r.val + k) % 11, by omega⟩ = c * v ⟨11 * b.val + r.val, by omega⟩ := by
  have hb := b.isLt; have hr := r.isLt
  induction k with
  | zero =>
    refine ⟨GF4.one, by decide, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    have h1 : ∀ x : GF4, GF4.one * x = x := fun x => by cases x <;> rfl
    rw [h1]
    congr 1; ext; dsimp; omega
  | succ k ih =>
    obtain ⟨c, hc, hval⟩ := ih
    by_cases h0 : (11 * b.val + (r.val + (k + 1)) % 11) % 11 = 0
    · refine ⟨GF4.w2 * c, GF4.w2_mul_ne_zero hc, ?_⟩
      rw [Function.iterate_succ_apply', tau_apply]
      simp only [h0, ↓reduceDIte]
      have heq : (⟨11 * b.val + (r.val + (k + 1)) % 11 + 10, by omega⟩ : Fin 33) =
          ⟨11 * b.val + (r.val + k) % 11, by omega⟩ := by ext; dsimp; omega
      rw [heq, hval, GF4.mul_assoc]
    · refine ⟨c, hc, ?_⟩
      rw [Function.iterate_succ_apply', tau_apply]
      simp only [h0, ↓reduceDIte]
      have heq : (⟨11 * b.val + (r.val + (k + 1)) % 11 - 1, by omega⟩ : Fin 33) =
          ⟨11 * b.val + (r.val + k) % 11, by omega⟩ := by ext; dsimp; omega
      rw [heq, hval]

private lemma tau_preserves_block_support (v : Fin 33 → GF4) (k : ℕ) (b : Fin 3) (r : Fin 11) :
    (tau^[k] v) ⟨11 * b.val + (r.val + k) % 11, by omega⟩ ≠ 0 ↔
      v ⟨11 * b.val + r.val, by omega⟩ ≠ 0 := by
  obtain ⟨c, hc, hval⟩ := tau_shift_single_val v k b r
  rw [hval]
  constructor
  · intro hne hv; apply hne; rw [hv, GF4.mul_zero]
  · intro hv
    cases c with
    | zero => exact absurd rfl hc
    | one =>
      have h1 : ∀ x : GF4, GF4.one * x = x := fun x => by cases x <;> rfl
      rw [h1]; exact hv
    | w =>
      cases h : v ⟨11 * b.val + r.val, by omega⟩ with
      | zero => exact absurd h hv
      | one => decide
      | w => decide
      | w2 => decide
    | w2 => exact GF4.w2_mul_ne_zero hv

private lemma tau_preserves_weight (v : Fin 33 → GF4) (k : ℕ) :
    hammingWeight (tau^[k] v) = hammingWeight v := by
  unfold hammingWeight
  refine Finset.card_bij
    (fun (j : Fin 33) _ => ⟨11 * (j.val / 11) + (j.val % 11 + (11 - k % 11)) % 11, by omega⟩)
    ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hshift := tau_preserves_block_support v k ⟨j.val / 11, by omega⟩
      ⟨(j.val % 11 + (11 - k % 11)) % 11, by omega⟩
    have hpos : (⟨11 * (j.val / 11) + ((j.val % 11 + (11 - k % 11)) % 11 + k) % 11, by omega⟩ : Fin 33) = j := by
      ext; dsimp; omega
    rw [hpos] at hshift
    exact hshift.mp hj
  · intro j₁ _ j₂ _ heq
    simp only [Fin.mk.injEq] at heq
    ext; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨11 * (j.val / 11) + (j.val % 11 + k) % 11, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hshift := tau_preserves_block_support v k ⟨j.val / 11, by omega⟩ ⟨j.val % 11, by omega⟩
      have hpos : (⟨11 * (j.val / 11) + j.val % 11, by omega⟩ : Fin 33) = j := by
        ext; dsimp; omega
      rw [hpos] at hshift
      exact hshift.mpr hj
    · ext; dsimp; omega

/-! ### Part 4: 4,611-Orbit BST Certificate (Pure Kernel `rfl`, Zero `native_decide`) -/

private inductive CertBST where
  | e : CertBST
  | n : ℕ → ℕ → CertBST → CertBST → CertBST

private def CertBST.get (key : ℕ) : CertBST → Option ℕ
  | .e => none
  | .n k v l r =>
    if key < k then CertBST.get key l
    else if k < key then CertBST.get key r
    else some v

private def certSub0 : CertBST := (CertBST.n 1027 2343 (CertBST.n 114 446523 (CertBST.n 67 2277 (CertBST.n 23 297330 (CertBST.n 17 1155 (CertBST.n 6 3300 (CertBST.n 5 1122 (CertBST.n 1 0 CertBST.e CertBST.e) CertBST.e) (CertBST.n 7 2211 CertBST.e CertBST.e)) (CertBST.n 21 153582 (CertBST.n 19 2244 (CertBST.n 18 3333 CertBST.e CertBST.e) CertBST.e) (CertBST.n 22 441078 CertBST.e CertBST.e))) (CertBST.n 30 442167 (CertBST.n 27 299508 (CertBST.n 26 443256 (CertBST.n 25 155760 CertBST.e CertBST.e) CertBST.e) (CertBST.n 29 154671 CertBST.e CertBST.e)) (CertBST.n 65 1188 (CertBST.n 31 298419 CertBST.e CertBST.e) (CertBST.n 66 3366 CertBST.e CertBST.e)))) (CertBST.n 79 184074 (CertBST.n 74 471570 (CertBST.n 71 328911 (CertBST.n 70 330000 (CertBST.n 69 327822 CertBST.e CertBST.e) CertBST.e) (CertBST.n 73 472659 CertBST.e CertBST.e)) (CertBST.n 77 186252 (CertBST.n 75 473748 CertBST.e CertBST.e) (CertBST.n 78 185163 CertBST.e CertBST.e))) (CertBST.n 98 447612 (CertBST.n 83 301686 (CertBST.n 82 445434 (CertBST.n 81 157938 CertBST.e CertBST.e) CertBST.e) (CertBST.n 97 160116 CertBST.e CertBST.e)) (CertBST.n 101 543807 (CertBST.n 99 303864 CertBST.e CertBST.e) (CertBST.n 113 159027 CertBST.e CertBST.e))))) (CertBST.n 290 452001 (CertBST.n 266 467214 (CertBST.n 261 323466 (CertBST.n 258 3399 (CertBST.n 257 1221 (CertBST.n 115 302775 CertBST.e CertBST.e) CertBST.e) (CertBST.n 259 2310 CertBST.e CertBST.e)) (CertBST.n 263 324555 (CertBST.n 262 325644 CertBST.e CertBST.e) (CertBST.n 265 468303 CertBST.e CertBST.e))) (CertBST.n 273 162327 (CertBST.n 270 180807 (CertBST.n 269 181896 (CertBST.n 267 469392 CertBST.e CertBST.e) CertBST.e) (CertBST.n 271 179718 CertBST.e CertBST.e)) (CertBST.n 275 306075 (CertBST.n 274 449823 CertBST.e CertBST.e) (CertBST.n 289 164505 CertBST.e CertBST.e)))) (CertBST.n 366 399344 (CertBST.n 321 162294 (CertBST.n 306 450912 (CertBST.n 305 163416 (CertBST.n 291 308253 CertBST.e CertBST.e) CertBST.e) (CertBST.n 307 307164 CertBST.e CertBST.e)) (CertBST.n 323 306042 (CertBST.n 322 449790 CertBST.e CertBST.e) (CertBST.n 354 573375 CertBST.e CertBST.e))) (CertBST.n 450 450879 (CertBST.n 387 308220 (CertBST.n 386 451968 (CertBST.n 385 164472 CertBST.e CertBST.e) CertBST.e) (CertBST.n 449 163383 CertBST.e CertBST.e)) (CertBST.n 1025 1254 (CertBST.n 451 307131 CertBST.e CertBST.e) (CertBST.n 1026 3432 CertBST.e CertBST.e)))))) (CertBST.n 1283 310398 (CertBST.n 1067 399267 (CertBST.n 1039 175362 (CertBST.n 1034 462858 (CertBST.n 1031 320199 (CertBST.n 1030 321288 (CertBST.n 1029 319110 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1033 463947 CertBST.e CertBST.e)) (CertBST.n 1037 177540 (CertBST.n 1035 465036 CertBST.e CertBST.e) (CertBST.n 1038 176451 CertBST.e CertBST.e))) (CertBST.n 1050 372878 (CertBST.n 1043 324588 (CertBST.n 1042 325677 (CertBST.n 1041 323499 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1049 276078 CertBST.e CertBST.e)) (CertBST.n 1058 467247 (CertBST.n 1057 468336 CertBST.e CertBST.e) (CertBST.n 1059 469425 CertBST.e CertBST.e)))) (CertBST.n 1154 456357 (CertBST.n 1090 454179 (CertBST.n 1075 179751 (CertBST.n 1074 180840 (CertBST.n 1073 181929 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1089 166683 CertBST.e CertBST.e)) (CertBST.n 1127 570438 (CertBST.n 1091 310431 CertBST.e CertBST.e) (CertBST.n 1153 168861 CertBST.e CertBST.e))) (CertBST.n 1251 280500 (CertBST.n 1218 455268 (CertBST.n 1217 167772 (CertBST.n 1155 312609 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1219 311520 CertBST.e CertBST.e)) (CertBST.n 1281 166650 (CertBST.n 1261 563805 CertBST.e CertBST.e) (CertBST.n 1282 454146 CertBST.e CertBST.e))))) (CertBST.n 2014 402677 (CertBST.n 1649 408045 (CertBST.n 1537 168828 (CertBST.n 1462 376101 (CertBST.n 1339 417879 (CertBST.n 1318 255266 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1485 268730 CertBST.e CertBST.e)) (CertBST.n 1539 312576 (CertBST.n 1538 456324 CertBST.e CertBST.e) (CertBST.n 1614 529881 CertBST.e CertBST.e))) (CertBST.n 1795 311487 (CertBST.n 1793 167739 (CertBST.n 1738 551507 (CertBST.n 1694 538494 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1794 455235 CertBST.e CertBST.e)) (CertBST.n 1886 400323 (CertBST.n 1813 568095 CertBST.e CertBST.e) (CertBST.n 1975 402248 CertBST.e CertBST.e)))) (CertBST.n 4111 171006 (CertBST.n 4106 458502 (CertBST.n 4103 315843 (CertBST.n 4102 316932 (CertBST.n 4101 314754 CertBST.e CertBST.e) CertBST.e) (CertBST.n 4105 459591 CertBST.e CertBST.e)) (CertBST.n 4109 173184 (CertBST.n 4107 460680 CertBST.e CertBST.e) (CertBST.n 4110 172095 CertBST.e CertBST.e))) (CertBST.n 4130 462891 (CertBST.n 4115 320232 (CertBST.n 4114 321321 (CertBST.n 4113 319143 CertBST.e CertBST.e) CertBST.e) (CertBST.n 4129 463980 CertBST.e CertBST.e)) (CertBST.n 4133 528825 (CertBST.n 4131 465069 CertBST.e CertBST.e) (CertBST.n 4145 177573 CertBST.e CertBST.e)))))))
private def certSub1 : CertBST := (CertBST.n 5891 278476 (CertBST.n 4578 417747 (CertBST.n 4282 254133 (CertBST.n 4198 565752 (CertBST.n 4165 429693 (CertBST.n 4162 458568 (CertBST.n 4161 171072 (CertBST.n 4147 175395 CertBST.e CertBST.e) CertBST.e) (CertBST.n 4163 314820 CertBST.e CertBST.e)) (CertBST.n 4193 280467 (CertBST.n 4181 574530 CertBST.e CertBST.e) (CertBST.n 4197 1892 CertBST.e CertBST.e))) (CertBST.n 4225 173250 (CertBST.n 4205 425304 (CertBST.n 4201 570141 (CertBST.n 4199 420915 CertBST.e CertBST.e) CertBST.e) (CertBST.n 4213 284856 CertBST.e CertBST.e)) (CertBST.n 4227 316998 (CertBST.n 4226 460746 CertBST.e CertBST.e) (CertBST.n 4261 387255 CertBST.e CertBST.e)))) (CertBST.n 4333 559416 (CertBST.n 4297 390225 (CertBST.n 4290 459657 (CertBST.n 4289 172161 (CertBST.n 4285 219362 CertBST.e CertBST.e) CertBST.e) (CertBST.n 4291 315909 CertBST.e CertBST.e)) (CertBST.n 4319 398970 (CertBST.n 4305 428450 CertBST.e CertBST.e) (CertBST.n 4325 242418 CertBST.e CertBST.e))) (CertBST.n 4398 426701 (CertBST.n 4354 458535 (CertBST.n 4353 171039 (CertBST.n 4335 415844 CertBST.e CertBST.e) CertBST.e) (CertBST.n 4355 314787 CertBST.e CertBST.e)) (CertBST.n 4555 568898 (CertBST.n 4453 533214 CertBST.e CertBST.e) (CertBST.n 4567 271590 CertBST.e CertBST.e))))) (CertBST.n 5325 568227 (CertBST.n 4790 214962 (CertBST.n 4647 242231 (CertBST.n 4610 460713 (CertBST.n 4609 173217 (CertBST.n 4583 386045 CertBST.e CertBST.e) CertBST.e) (CertBST.n 4611 316965 CertBST.e CertBST.e)) (CertBST.n 4709 246807 (CertBST.n 4685 374121 CertBST.e CertBST.e) (CertBST.n 4754 569327 CertBST.e CertBST.e))) (CertBST.n 5165 286209 (CertBST.n 4867 315876 (CertBST.n 4866 459624 (CertBST.n 4865 172128 CertBST.e CertBST.e) CertBST.e) (CertBST.n 4965 391644 CertBST.e CertBST.e)) (CertBST.n 5229 572616 (CertBST.n 5221 539418 CertBST.e CertBST.e) (CertBST.n 5293 431046 CertBST.e CertBST.e)))) (CertBST.n 5411 513392 (CertBST.n 5357 4180 (CertBST.n 5349 563838 (CertBST.n 5345 277431 (CertBST.n 5341 281820 CertBST.e CertBST.e) CertBST.e) (CertBST.n 5353 422268 CertBST.e CertBST.e)) (CertBST.n 5359 559449 (CertBST.n 5358 273042 CertBST.e CertBST.e) (CertBST.n 5373 426657 CertBST.e CertBST.e))) (CertBST.n 5695 530816 (CertBST.n 5613 555027 (CertBST.n 5462 236709 (CertBST.n 5437 574871 CertBST.e CertBST.e) CertBST.e) (CertBST.n 5658 573969 CertBST.e CertBST.e)) (CertBST.n 5855 568238 (CertBST.n 5723 227634 CertBST.e CertBST.e) (CertBST.n 5869 268620 CertBST.e CertBST.e)))))) (CertBST.n 16450 321354 (CertBST.n 7138 249920 (CertBST.n 6331 535106 (CertBST.n 6125 413457 (CertBST.n 6098 398255 (CertBST.n 6033 426195 (CertBST.n 5981 249788 CertBST.e CertBST.e) CertBST.e) (CertBST.n 6123 277376 CertBST.e CertBST.e)) (CertBST.n 6251 276672 (CertBST.n 6245 249744 CertBST.e CertBST.e) (CertBST.n 6262 277398 CertBST.e CertBST.e))) (CertBST.n 6691 397991 (CertBST.n 6509 224433 (CertBST.n 6437 356543 (CertBST.n 6381 417846 CertBST.e CertBST.e) CertBST.e) (CertBST.n 6622 268796 CertBST.e CertBST.e)) (CertBST.n 6994 281963 (CertBST.n 6715 563783 CertBST.e CertBST.e) (CertBST.n 7114 552860 CertBST.e CertBST.e)))) (CertBST.n 7606 429539 (CertBST.n 7405 273009 (CertBST.n 7282 198561 (CertBST.n 7269 394581 (CertBST.n 7234 557007 CertBST.e CertBST.e) CertBST.e) (CertBST.n 7323 422235 CertBST.e CertBST.e)) (CertBST.n 7498 282711 (CertBST.n 7445 273152 CertBST.e CertBST.e) (CertBST.n 7531 260711 CertBST.e CertBST.e))) (CertBST.n 7921 251988 (CertBST.n 7831 390324 (CertBST.n 7779 271568 (CertBST.n 7713 259743 CertBST.e CertBST.e) CertBST.e) (CertBST.n 7909 387035 CertBST.e CertBST.e)) (CertBST.n 8047 497706 (CertBST.n 8018 407913 CertBST.e CertBST.e) (CertBST.n 16449 319176 CertBST.e CertBST.e))))) (CertBST.n 16947 269412 (CertBST.n 16579 175428 (CertBST.n 16533 555929 (CertBST.n 16514 462924 (CertBST.n 16513 464013 (CertBST.n 16451 320265 CertBST.e CertBST.e) CertBST.e) (CertBST.n 16515 465102 CertBST.e CertBST.e)) (CertBST.n 16577 177606 (CertBST.n 16563 273801 CertBST.e CertBST.e) (CertBST.n 16578 176517 CertBST.e CertBST.e))) (CertBST.n 16790 416526 (CertBST.n 16787 400026 (CertBST.n 16757 430562 (CertBST.n 16738 428538 CertBST.e CertBST.e) CertBST.e) (CertBST.n 16789 271689 CertBST.e CertBST.e)) (CertBST.n 16819 415371 (CertBST.n 16791 561363 CertBST.e CertBST.e) (CertBST.n 16843 224895 CertBST.e CertBST.e)))) (CertBST.n 17074 544104 (CertBST.n 17027 406593 (CertBST.n 17009 573639 (CertBST.n 16986 416691 (CertBST.n 16970 541992 CertBST.e CertBST.e) CertBST.e) (CertBST.n 17011 410982 CertBST.e CertBST.e)) (CertBST.n 17059 551430 (CertBST.n 17043 265023 CertBST.e CertBST.e) (CertBST.n 17073 254430 CertBST.e CertBST.e))) (CertBST.n 17115 526581 (CertBST.n 17083 260634 (CertBST.n 17079 547041 (CertBST.n 17075 3047 CertBST.e CertBST.e) CertBST.e) (CertBST.n 17087 402204 CertBST.e CertBST.e)) (CertBST.n 17174 563486 (CertBST.n 17139 555819 CertBST.e CertBST.e) (CertBST.n 17197 572627 CertBST.e CertBST.e)))))))
private def certSub2 : CertBST := (CertBST.n 19346 552882 (CertBST.n 18269 416427 (CertBST.n 18001 274065 (CertBST.n 17758 528726 (CertBST.n 17521 282843 (CertBST.n 17361 286968 (CertBST.n 17331 560208 (CertBST.n 17246 391545 CertBST.e CertBST.e) CertBST.e) (CertBST.n 17502 242319 CertBST.e CertBST.e)) (CertBST.n 17743 402622 (CertBST.n 17727 426569 CertBST.e CertBST.e) (CertBST.n 17747 406736 CertBST.e CertBST.e))) (CertBST.n 17899 415668 (CertBST.n 17845 499917 (CertBST.n 17830 567963 (CertBST.n 17777 424413 CertBST.e CertBST.e) CertBST.e) (CertBST.n 17846 234531 CertBST.e CertBST.e)) (CertBST.n 17969 564861 (CertBST.n 17965 415448 CertBST.e CertBST.e) (CertBST.n 17985 415635 CertBST.e CertBST.e)))) (CertBST.n 18097 420024 (CertBST.n 18035 280764 (CertBST.n 18033 1969 (CertBST.n 18017 560472 (CertBST.n 18014 387156 CertBST.e CertBST.e) CertBST.e) (CertBST.n 18034 425601 CertBST.e CertBST.e)) (CertBST.n 18041 285153 (CertBST.n 18037 574827 CertBST.e CertBST.e) (CertBST.n 18045 429990 CertBST.e CertBST.e))) (CertBST.n 18254 570042 (CertBST.n 18161 278454 (CertBST.n 18139 236907 (CertBST.n 18099 564597 CertBST.e CertBST.e) CertBST.e) (CertBST.n 18206 574431 CertBST.e CertBST.e)) (CertBST.n 18262 275979 (CertBST.n 18258 420816 CertBST.e CertBST.e) (CertBST.n 18266 565653 CertBST.e CertBST.e))))) (CertBST.n 18907 232518 (CertBST.n 18457 273779 (CertBST.n 18302 280368 (CertBST.n 18286 425205 (CertBST.n 18271 561264 (CertBST.n 18270 1991 CertBST.e CertBST.e) CertBST.e) (CertBST.n 18289 569250 CertBST.e CertBST.e)) (CertBST.n 18398 284757 (CertBST.n 18334 429594 CertBST.e CertBST.e) (CertBST.n 18406 409178 CertBST.e CertBST.e))) (CertBST.n 18673 282854 (CertBST.n 18645 568150 (CertBST.n 18539 276705 (CertBST.n 18499 354365 CertBST.e CertBST.e) CertBST.e) (CertBST.n 18651 522192 CertBST.e CertBST.e)) (CertBST.n 18825 572759 (CertBST.n 18797 224466 CertBST.e CertBST.e) (CertBST.n 18855 541893 CertBST.e CertBST.e)))) (CertBST.n 19155 509025 (CertBST.n 19075 563937 (CertBST.n 19035 517803 (CertBST.n 18971 228129 (CertBST.n 18914 563376 CertBST.e CertBST.e) CertBST.e) (CertBST.n 19057 428802 CertBST.e CertBST.e)) (CertBST.n 19123 278190 (CertBST.n 19099 372966 CertBST.e CertBST.e) (CertBST.n 19147 368577 CertBST.e CertBST.e))) (CertBST.n 19167 364188 (CertBST.n 19162 359799 (CertBST.n 19161 504636 (CertBST.n 19159 219351 CertBST.e CertBST.e) CertBST.e) (CertBST.n 19163 1562 CertBST.e CertBST.e)) (CertBST.n 19195 513414 (CertBST.n 19179 223740 CertBST.e CertBST.e) (CertBST.n 19294 246708 CertBST.e CertBST.e)))))) (CertBST.n 21069 515691 (CertBST.n 20217 255486 (CertBST.n 19881 219329 (CertBST.n 19473 408848 (CertBST.n 19419 377355 (CertBST.n 19397 564729 (CertBST.n 19375 345620 CertBST.e CertBST.e) CertBST.e) (CertBST.n 19431 245762 CertBST.e CertBST.e)) (CertBST.n 19786 570009 (CertBST.n 19773 425150 CertBST.e CertBST.e) (CertBST.n 19811 554334 CertBST.e CertBST.e))) (CertBST.n 20081 287232 (CertBST.n 19939 263208 (CertBST.n 19927 393536 (CertBST.n 19914 556237 CertBST.e CertBST.e) CertBST.e) (CertBST.n 20063 258654 CertBST.e CertBST.e)) (CertBST.n 20185 506858 (CertBST.n 20147 419760 CertBST.e CertBST.e) (CertBST.n 20187 381744 CertBST.e CertBST.e)))) (CertBST.n 20581 548196 (CertBST.n 20318 533115 (CertBST.n 20278 223806 (CertBST.n 20269 393910 (CertBST.n 20246 255563 CertBST.e CertBST.e) CertBST.e) (CertBST.n 20301 242880 CertBST.e CertBST.e)) (CertBST.n 20565 552959 (CertBST.n 20333 520938 CertBST.e CertBST.e) (CertBST.n 20566 281831 CertBST.e CertBST.e))) (CertBST.n 20850 506792 (CertBST.n 20661 389246 (CertBST.n 20654 259985 (CertBST.n 20587 275649 CertBST.e CertBST.e) CertBST.e) (CertBST.n 20845 223410 CertBST.e CertBST.e)) (CertBST.n 20914 504702 (CertBST.n 20855 373934 CertBST.e CertBST.e) (CertBST.n 20939 511302 CertBST.e CertBST.e))))) (CertBST.n 21881 278498 (CertBST.n 21431 268653 (CertBST.n 21405 550484 (CertBST.n 21265 509003 (CertBST.n 21211 416537 (CertBST.n 21171 568986 CertBST.e CertBST.e) CertBST.e) (CertBST.n 21287 528572 CertBST.e CertBST.e)) (CertBST.n 21429 413490 (CertBST.n 21427 406934 CertBST.e CertBST.e) (CertBST.n 21430 555060 CertBST.e CertBST.e))) (CertBST.n 21778 566027 (CertBST.n 21611 277827 (CertBST.n 21601 570482 (CertBST.n 21473 511214 CertBST.e CertBST.e) CertBST.e) (CertBST.n 21741 568194 CertBST.e CertBST.e)) (CertBST.n 21869 225588 (CertBST.n 21857 234729 CertBST.e CertBST.e) (CertBST.n 21875 408815 CertBST.e CertBST.e)))) (CertBST.n 22359 398112 (CertBST.n 22183 557304 (CertBST.n 22069 533027 (CertBST.n 21941 498828 (CertBST.n 21910 285065 CertBST.e CertBST.e) CertBST.e) (CertBST.n 22129 403656 CertBST.e CertBST.e)) (CertBST.n 22209 256685 (CertBST.n 22185 211629 CertBST.e CertBST.e) (CertBST.n 22245 404613 CertBST.e CertBST.e))) (CertBST.n 22474 274076 (CertBST.n 22417 281358 (CertBST.n 22382 385902 (CertBST.n 22366 395934 CertBST.e CertBST.e) CertBST.e) (CertBST.n 22445 547448 CertBST.e CertBST.e)) (CertBST.n 22571 537042 (CertBST.n 22566 410993 CertBST.e CertBST.e) (CertBST.n 22603 246246 CertBST.e CertBST.e)))))))
private def certSub3 : CertBST := (CertBST.n 25478 229284 (CertBST.n 23291 422224 (CertBST.n 22885 376860 (CertBST.n 22699 395472 (CertBST.n 22635 2079 (CertBST.n 22633 429132 (CertBST.n 22631 386694 (CertBST.n 22627 241857 CertBST.e CertBST.e) CertBST.e) (CertBST.n 22634 284295 CertBST.e CertBST.e)) (CertBST.n 22639 528264 (CertBST.n 22637 484770 CertBST.e CertBST.e) (CertBST.n 22651 532653 CertBST.e CertBST.e))) (CertBST.n 22861 381249 (CertBST.n 22806 287001 (CertBST.n 22763 250635 (CertBST.n 22730 259248 CertBST.e CertBST.e) CertBST.e) (CertBST.n 22829 480381 CertBST.e CertBST.e)) (CertBST.n 22877 526086 (CertBST.n 22865 573815 CertBST.e CertBST.e) (CertBST.n 22881 521697 CertBST.e CertBST.e)))) (CertBST.n 23010 276969 (CertBST.n 22894 517308 (CertBST.n 22891 276771 (CertBST.n 22889 232023 (CertBST.n 22886 284702 CertBST.e CertBST.e) CertBST.e) (CertBST.n 22893 1683 CertBST.e CertBST.e)) (CertBST.n 22909 236412 (CertBST.n 22895 372471 CertBST.e CertBST.e) (CertBST.n 22957 338811 CertBST.e CertBST.e))) (CertBST.n 23149 343200 (CertBST.n 23125 393624 (CertBST.n 23091 539583 (CertBST.n 23021 193974 CertBST.e CertBST.e) CertBST.e) (CertBST.n 23147 275682 CertBST.e CertBST.e)) (CertBST.n 23207 515493 (CertBST.n 23198 254463 CertBST.e CertBST.e) (CertBST.n 23259 371712 CertBST.e CertBST.e))))) (CertBST.n 24386 260810 (CertBST.n 23705 287397 (CertBST.n 23493 419892 (CertBST.n 23405 198363 (CertBST.n 23403 277860 (CertBST.n 23323 404426 CertBST.e CertBST.e) CertBST.e) (CertBST.n 23435 391677 CertBST.e CertBST.e)) (CertBST.n 23638 268631 (CertBST.n 23586 285197 CertBST.e CertBST.e) (CertBST.n 23659 276738 CertBST.e CertBST.e))) (CertBST.n 23882 424281 (CertBST.n 23785 255332 (CertBST.n 23758 574706 (CertBST.n 23755 425117 CertBST.e CertBST.e) CertBST.e) (CertBST.n 23799 411059 CertBST.e CertBST.e)) (CertBST.n 24229 287441 (CertBST.n 23917 224499 CertBST.e CertBST.e) (CertBST.n 24262 372900 CertBST.e CertBST.e)))) (CertBST.n 25058 560439 (CertBST.n 24858 429506 (CertBST.n 24727 400444 (CertBST.n 24667 409112 (CertBST.n 24431 498795 CertBST.e CertBST.e) CertBST.e) (CertBST.n 24762 403359 CertBST.e CertBST.e)) (CertBST.n 25013 497772 (CertBST.n 24919 568865 CertBST.e CertBST.e) (CertBST.n 25035 369732 CertBST.e CertBST.e))) (CertBST.n 25278 389466 (CertBST.n 25242 422180 (CertBST.n 25143 548174 (CertBST.n 25102 430661 CertBST.e CertBST.e) CertBST.e) (CertBST.n 25267 282579 CertBST.e CertBST.e)) (CertBST.n 25387 539088 (CertBST.n 25341 372801 CertBST.e CertBST.e) (CertBST.n 25463 280632 CertBST.e CertBST.e)))))) (CertBST.n 26850 411213 (CertBST.n 26082 274032 (CertBST.n 26005 378048 (CertBST.n 25909 500016 (CertBST.n 25781 497805 (CertBST.n 25595 417593 (CertBST.n 25573 249854 CertBST.e CertBST.e) CertBST.e) (CertBST.n 25893 559196 CertBST.e CertBST.e)) (CertBST.n 25979 404822 (CertBST.n 25973 498927 CertBST.e CertBST.e) (CertBST.n 25989 519618 CertBST.e CertBST.e))) (CertBST.n 26039 369270 (CertBST.n 26037 3762 (CertBST.n 26033 228822 (CertBST.n 26021 233211 CertBST.e CertBST.e) CertBST.e) (CertBST.n 26038 510840 CertBST.e CertBST.e)) (CertBST.n 26045 373659 (CertBST.n 26041 515229 CertBST.e CertBST.e) (CertBST.n 26081 234564 CertBST.e CertBST.e)))) (CertBST.n 26459 551815 (CertBST.n 26273 276353 (CertBST.n 26225 548493 (CertBST.n 26101 497838 (CertBST.n 26095 395747 CertBST.e CertBST.e) CertBST.e) (CertBST.n 26255 569118 CertBST.e CertBST.e)) (CertBST.n 26293 498894 (CertBST.n 26278 363066 CertBST.e CertBST.e) (CertBST.n 26367 559526 CertBST.e CertBST.e))) (CertBST.n 26735 572495 (CertBST.n 26549 499983 (CertBST.n 26482 391391 (CertBST.n 26462 537504 CertBST.e CertBST.e) CertBST.e) (CertBST.n 26731 277794 CertBST.e CertBST.e)) (CertBST.n 26789 573287 (CertBST.n 26742 426624 CertBST.e CertBST.e) (CertBST.n 26837 368478 CertBST.e CertBST.e))))) (CertBST.n 27347 262988 (CertBST.n 27090 260865 (CertBST.n 26989 225555 (CertBST.n 26919 407792 (CertBST.n 26914 265254 (CertBST.n 26865 561231 CertBST.e CertBST.e) CertBST.e) (CertBST.n 26978 551661 CertBST.e CertBST.e)) (CertBST.n 27061 498861 (CertBST.n 27042 406824 CertBST.e CertBST.e) (CertBST.n 27074 547272 CertBST.e CertBST.e))) (CertBST.n 27114 542883 (CertBST.n 27107 393657 (CertBST.n 27106 4268 (CertBST.n 27105 252087 CertBST.e CertBST.e) CertBST.e) (CertBST.n 27110 398046 CertBST.e CertBST.e)) (CertBST.n 27122 402435 (CertBST.n 27118 256476 CertBST.e CertBST.e) (CertBST.n 27229 551848 CertBST.e CertBST.e)))) (CertBST.n 27785 565631 (CertBST.n 27555 559471 (CertBST.n 27362 269643 (CertBST.n 27355 516549 (CertBST.n 27354 395780 CertBST.e CertBST.e) CertBST.e) (CertBST.n 27411 552156 CertBST.e CertBST.e)) (CertBST.n 27598 559504 (CertBST.n 27589 278322 CertBST.e CertBST.e) (CertBST.n 27618 556050 CertBST.e CertBST.e))) (CertBST.n 28086 265441 (CertBST.n 27977 544181 (CertBST.n 27837 275583 (CertBST.n 27807 559559 CertBST.e CertBST.e) CertBST.e) (CertBST.n 28085 499950 CertBST.e CertBST.e)) (CertBST.n 28243 272690 (CertBST.n 28130 415602 CertBST.e CertBST.e) (CertBST.n 28261 220451 CertBST.e CertBST.e)))))))
private def certSub4 : CertBST := (CertBST.n 31557 406725 (CertBST.n 29910 277761 (CertBST.n 29163 493746 (CertBST.n 29067 356565 (CertBST.n 28875 360954 (CertBST.n 28537 269423 (CertBST.n 28442 236808 (CertBST.n 28342 223344 CertBST.e CertBST.e) CertBST.e) (CertBST.n 28798 424028 CertBST.e CertBST.e)) (CertBST.n 28939 211728 (CertBST.n 28895 258522 CertBST.e CertBST.e) (CertBST.n 29003 498135 CertBST.e CertBST.e))) (CertBST.n 29130 343398 (CertBST.n 29127 202950 (CertBST.n 29123 489357 (CertBST.n 29110 271700 CertBST.e CertBST.e) CertBST.e) (CertBST.n 29129 484968 CertBST.e CertBST.e)) (CertBST.n 29135 347787 (CertBST.n 29131 3674 CertBST.e CertBST.e) (CertBST.n 29147 352176 CertBST.e CertBST.e)))) (CertBST.n 29363 424149 (CertBST.n 29250 277134 (CertBST.n 29207 552530 (CertBST.n 29202 258896 (CertBST.n 29179 207339 CertBST.e CertBST.e) CertBST.e) (CertBST.n 29222 259589 CertBST.e CertBST.e)) (CertBST.n 29287 274230 (CertBST.n 29253 396088 CertBST.e CertBST.e) (CertBST.n 29325 417934 CertBST.e CertBST.e))) (CertBST.n 29643 502524 (CertBST.n 29630 569228 (CertBST.n 29539 415415 (CertBST.n 29387 216117 CertBST.e CertBST.e) CertBST.e) (CertBST.n 29637 415503 CertBST.e CertBST.e)) (CertBST.n 29750 426305 (CertBST.n 29669 287265 CertBST.e CertBST.e) (CertBST.n 29774 555148 CertBST.e CertBST.e))))) (CertBST.n 30827 275616 (CertBST.n 30327 544148 (CertBST.n 30153 409244 (CertBST.n 30131 269786 (CertBST.n 30087 264011 (CertBST.n 30010 559163 CertBST.e CertBST.e) CertBST.e) (CertBST.n 30133 497739 CertBST.e CertBST.e)) (CertBST.n 30291 267498 (CertBST.n 30155 365343 CertBST.e CertBST.e) (CertBST.n 30321 258819 CertBST.e CertBST.e))) (CertBST.n 30551 521070 (CertBST.n 30443 415712 (CertBST.n 30435 552629 (CertBST.n 30406 285824 CertBST.e CertBST.e) CertBST.e) (CertBST.n 30526 560582 CertBST.e CertBST.e)) (CertBST.n 30661 560340 (CertBST.n 30558 251097 CertBST.e CertBST.e) (CertBST.n 30683 225522 CertBST.e CertBST.e)))) (CertBST.n 31179 506913 (CertBST.n 31085 223377 (CertBST.n 30935 277013 (CertBST.n 30925 284768 (CertBST.n 30917 555951 CertBST.e CertBST.e) CertBST.e) (CertBST.n 30995 568931 CertBST.e CertBST.e)) (CertBST.n 31129 560219 (CertBST.n 31090 397892 CertBST.e CertBST.e) (CertBST.n 31173 411114 CertBST.e CertBST.e))) (CertBST.n 31451 230142 (CertBST.n 31429 269544 (CertBST.n 31414 371789 (CertBST.n 31202 421806 CertBST.e CertBST.e) CertBST.e) (CertBST.n 31450 499884 CertBST.e CertBST.e)) (CertBST.n 31493 551562 (CertBST.n 31471 268686 CertBST.e CertBST.e) (CertBST.n 31511 539792 CertBST.e CertBST.e)))))) (CertBST.n 66894 559152 (CertBST.n 32211 408023 (CertBST.n 31701 260766 (CertBST.n 31686 538395 (CertBST.n 31681 256377 (CertBST.n 31621 265155 (CertBST.n 31558 503525 CertBST.e CertBST.e) CertBST.e) (CertBST.n 31685 2915 CertBST.e CertBST.e)) (CertBST.n 31689 542784 (CertBST.n 31687 393558 CertBST.e CertBST.e) (CertBST.n 31693 397947 CertBST.e CertBST.e))) (CertBST.n 32015 421157 (CertBST.n 31857 278465 (CertBST.n 31733 547173 (CertBST.n 31717 402336 CertBST.e CertBST.e) CertBST.e) (CertBST.n 31899 281787 CertBST.e CertBST.e)) (CertBST.n 32167 278135 (CertBST.n 32022 529727 CertBST.e CertBST.e) (CertBST.n 32203 220506 CertBST.e CertBST.e)))) (CertBST.n 32713 384824 (CertBST.n 32547 424402 (CertBST.n 32333 381711 (CertBST.n 32269 502469 (CertBST.n 32254 513326 CertBST.e CertBST.e) CertBST.e) (CertBST.n 32371 567765 CertBST.e CertBST.e)) (CertBST.n 32703 268257 (CertBST.n 32694 543906 CertBST.e CertBST.e) (CertBST.n 32709 273933 CertBST.e CertBST.e))) (CertBST.n 66787 425337 (CertBST.n 66706 412170 (CertBST.n 66638 417582 (CertBST.n 32735 550418 CertBST.e CertBST.e) CertBST.e) (CertBST.n 66749 259721 CertBST.e CertBST.e)) (CertBST.n 66871 555038 (CertBST.n 66858 277530 CertBST.e CertBST.e) (CertBST.n 66882 417978 CertBST.e CertBST.e))))) (CertBST.n 67278 413193 (CertBST.n 67151 255189 (CertBST.n 67142 404415 (CertBST.n 67086 268356 (CertBST.n 67027 431123 (CertBST.n 66997 495528 CertBST.e CertBST.e) CertBST.e) (CertBST.n 67138 545985 CertBST.e CertBST.e)) (CertBST.n 67149 541596 (CertBST.n 67146 259578 CertBST.e CertBST.e) (CertBST.n 67150 4103 CertBST.e CertBST.e))) (CertBST.n 67182 408804 (CertBST.n 67155 556974 (CertBST.n 67154 412137 (CertBST.n 67153 267300 CertBST.e CertBST.e) CertBST.e) (CertBST.n 67166 263967 CertBST.e CertBST.e)) (CertBST.n 67214 554763 (CertBST.n 67198 550374 CertBST.e CertBST.e) (CertBST.n 67249 556545 CertBST.e CertBST.e)))) (CertBST.n 67745 560560 (CertBST.n 67603 254166 (CertBST.n 67429 273702 (CertBST.n 67406 272745 (CertBST.n 67349 426525 CertBST.e CertBST.e) CertBST.e) (CertBST.n 67505 548273 CertBST.e CertBST.e)) (CertBST.n 67697 570174 (CertBST.n 67681 517682 CertBST.e CertBST.e) (CertBST.n 67730 267333 CertBST.e CertBST.e))) (CertBST.n 67874 546381 (CertBST.n 67861 411026 (CertBST.n 67850 550770 (CertBST.n 67777 403392 CertBST.e CertBST.e) CertBST.e) (CertBST.n 67866 264363 CertBST.e CertBST.e)) (CertBST.n 67881 255585 (CertBST.n 67878 259974 CertBST.e CertBST.e) (CertBST.n 67882 4081 CertBST.e CertBST.e)))))))
private def certSub5 : CertBST := (CertBST.n 71915 224807 (CertBST.n 69198 421971 (CertBST.n 68695 563453 (CertBST.n 68174 563541 (CertBST.n 68001 281765 (CertBST.n 67946 413589 (CertBST.n 67898 409200 (CertBST.n 67886 404811 CertBST.e CertBST.e) CertBST.e) (CertBST.n 67966 428373 CertBST.e CertBST.e)) (CertBST.n 68074 268752 (CertBST.n 68010 555159 CertBST.e CertBST.e) (CertBST.n 68138 273141 CertBST.e CertBST.e))) (CertBST.n 68394 559548 (CertBST.n 68303 394878 (CertBST.n 68302 250041 (CertBST.n 68301 539715 CertBST.e CertBST.e) CertBST.e) (CertBST.n 68347 277167 CertBST.e CertBST.e)) (CertBST.n 68519 525360 (CertBST.n 68487 243474 CertBST.e CertBST.e) (CertBST.n 68690 548229 CertBST.e CertBST.e)))) (CertBST.n 68786 399003 (CertBST.n 68758 249777 (CertBST.n 68754 1859 (CertBST.n 68753 535062 (CertBST.n 68715 535436 CertBST.e CertBST.e) CertBST.e) (CertBST.n 68755 245388 CertBST.e CertBST.e)) (CertBST.n 68766 539451 (CertBST.n 68762 394614 CertBST.e CertBST.e) (CertBST.n 68770 543840 CertBST.e CertBST.e))) (CertBST.n 69010 262944 (CertBST.n 68917 571857 (CertBST.n 68906 422367 (CertBST.n 68818 258555 CertBST.e CertBST.e) CertBST.e) (CertBST.n 68973 403667 CertBST.e CertBST.e)) (CertBST.n 69153 250965 (CertBST.n 69065 385044 CertBST.e CertBST.e) (CertBST.n 69183 281688 CertBST.e CertBST.e))))) (CertBST.n 70782 369578 (CertBST.n 69782 282447 (CertBST.n 69526 269709 (CertBST.n 69501 521664 (CertBST.n 69319 261052 (CertBST.n 69266 407781 CertBST.e CertBST.e) CertBST.e) (CertBST.n 69522 552618 CertBST.e CertBST.e)) (CertBST.n 69631 349965 (CertBST.n 69609 534149 CertBST.e CertBST.e) (CertBST.n 69733 552585 CertBST.e CertBST.e))) (CertBST.n 70482 242286 (CertBST.n 70177 532983 (CertBST.n 69998 260007 (CertBST.n 69894 271975 CertBST.e CertBST.e) CertBST.e) (CertBST.n 70301 221430 CertBST.e CertBST.e)) (CertBST.n 70515 572231 (CertBST.n 70509 430628 CertBST.e CertBST.e) (CertBST.n 70719 274175 CertBST.e CertBST.e)))) (CertBST.n 71246 281523 (CertBST.n 71115 282458 (CertBST.n 71009 230340 (CertBST.n 70893 572583 (CertBST.n 70845 555918 CertBST.e CertBST.e) CertBST.e) (CertBST.n 71093 494439 CertBST.e CertBST.e)) (CertBST.n 71201 391413 (CertBST.n 71194 572880 CertBST.e CertBST.e) (CertBST.n 71237 390522 CertBST.e CertBST.e))) (CertBST.n 71558 522159 (CertBST.n 71394 400455 (CertBST.n 71303 233409 (CertBST.n 71247 398288 CertBST.e CertBST.e) CertBST.e) (CertBST.n 71419 542828 CertBST.e CertBST.e)) (CertBST.n 71725 274208 (CertBST.n 71634 546029 CertBST.e CertBST.e) (CertBST.n 71871 526416 CertBST.e CertBST.e)))))) (CertBST.n 73367 535161 (CertBST.n 72993 528594 (CertBST.n 72295 277343 (CertBST.n 72134 276375 (CertBST.n 72062 286803 (CertBST.n 72015 539616 (CertBST.n 71978 426756 CertBST.e CertBST.e) CertBST.e) (CertBST.n 72133 566049 CertBST.e CertBST.e)) (CertBST.n 72221 416768 (CertBST.n 72135 421212 CertBST.e CertBST.e) (CertBST.n 72225 246576 CertBST.e CertBST.e))) (CertBST.n 72455 359810 (CertBST.n 72370 521103 (CertBST.n 72359 511104 (CertBST.n 72350 428769 CertBST.e CertBST.e) CertBST.e) (CertBST.n 72410 537317 CertBST.e CertBST.e)) (CertBST.n 72737 387024 (CertBST.n 72481 351087 CertBST.e CertBST.e) (CertBST.n 72850 271722 CertBST.e CertBST.e)))) (CertBST.n 73249 2123 (CertBST.n 73082 267201 (CertBST.n 73053 217107 (CertBST.n 73023 555170 (CertBST.n 73013 572946 CertBST.e CertBST.e) CertBST.e) (CertBST.n 73081 556875 CertBST.e CertBST.e)) (CertBST.n 73233 280236 (CertBST.n 73083 412038 CertBST.e CertBST.e) (CertBST.n 73242 429935 CertBST.e CertBST.e))) (CertBST.n 73261 277299 (CertBST.n 73253 422136 (CertBST.n 73251 559317 (CertBST.n 73250 272910 CertBST.e CertBST.e) CertBST.e) (CertBST.n 73257 563706 CertBST.e CertBST.e)) (CertBST.n 73313 429462 (CertBST.n 73265 425073 CertBST.e CertBST.e) (CertBST.n 73350 285263 CertBST.e CertBST.e))))) (CertBST.n 74426 570416 (CertBST.n 73819 561275 (CertBST.n 73583 356136 (CertBST.n 73478 384956 (CertBST.n 73441 284625 (CertBST.n 73377 574299 CertBST.e CertBST.e) CertBST.e) (CertBST.n 73505 242187 CertBST.e CertBST.e)) (CertBST.n 73679 546403 (CertBST.n 73637 349976 CertBST.e CertBST.e) (CertBST.n 73681 415690 CertBST.e CertBST.e))) (CertBST.n 74209 214940 (CertBST.n 74081 245058 (CertBST.n 73958 265166 (CertBST.n 73914 407748 CertBST.e CertBST.e) CertBST.e) (CertBST.n 74165 493383 CertBST.e CertBST.e)) (CertBST.n 74266 246675 (CertBST.n 74234 398024 CertBST.e CertBST.e) (CertBST.n 74303 426272 CertBST.e CertBST.e)))) (CertBST.n 75061 495627 (CertBST.n 74785 249821 (CertBST.n 74602 407000 (CertBST.n 74539 539121 (CertBST.n 74475 264077 CertBST.e CertBST.e) CertBST.e) (CertBST.n 74781 417824 CertBST.e CertBST.e)) (CertBST.n 74933 493416 (CertBST.n 74922 201872 CertBST.e CertBST.e) (CertBST.n 75038 548581 CertBST.e CertBST.e))) (CertBST.n 75173 493482 (CertBST.n 75155 421091 (CertBST.n 75141 494571 (CertBST.n 75125 494538 CertBST.e CertBST.e) CertBST.e) (CertBST.n 75157 495660 CertBST.e CertBST.e)) (CertBST.n 75189 3729 (CertBST.n 75185 228855 CertBST.e CertBST.e) (CertBST.n 75190 510873 CertBST.e CertBST.e)))))))
private def certSub6 : CertBST := (CertBST.n 79854 416900 (CertBST.n 77026 563915 (CertBST.n 75895 567776 (CertBST.n 75526 273812 (CertBST.n 75343 508970 (CertBST.n 75253 493449 (CertBST.n 75197 373692 (CertBST.n 75193 515262 CertBST.e CertBST.e) CertBST.e) (CertBST.n 75342 426360 CertBST.e CertBST.e)) (CertBST.n 75438 399377 (CertBST.n 75427 565664 CertBST.e CertBST.e) (CertBST.n 75445 494505 CertBST.e CertBST.e))) (CertBST.n 75741 422301 (CertBST.n 75597 565004 (CertBST.n 75570 404580 (CertBST.n 75563 273020 CertBST.e CertBST.e) CertBST.e) (CertBST.n 75701 495594 CertBST.e CertBST.e)) (CertBST.n 75889 564938 (CertBST.n 75753 245487 CertBST.e CertBST.e) (CertBST.n 75894 431013 CertBST.e CertBST.e)))) (CertBST.n 76579 271964 (CertBST.n 76213 494472 (CertBST.n 76074 568326 (CertBST.n 76059 570350 (CertBST.n 75957 569195 CertBST.e CertBST.e) CertBST.e) (CertBST.n 76158 573210 CertBST.e CertBST.e)) (CertBST.n 76510 268554 (CertBST.n 76242 381678 CertBST.e CertBST.e) (CertBST.n 76573 561737 CertBST.e CertBST.e))) (CertBST.n 76778 260832 (CertBST.n 76654 500247 (CertBST.n 76653 355410 (CertBST.n 76591 571791 CertBST.e CertBST.e) CertBST.e) (CertBST.n 76655 210573 CertBST.e CertBST.e)) (CertBST.n 76902 398211 (CertBST.n 76879 258192 CertBST.e CertBST.e) (CertBST.n 76946 416559 CertBST.e CertBST.e))))) (CertBST.n 78390 389510 (CertBST.n 77639 397914 (CertBST.n 77259 428978 (CertBST.n 77221 561704 (CertBST.n 77213 404800 (CertBST.n 77109 574035 CertBST.e CertBST.e) CertBST.e) (CertBST.n 77237 495561 CertBST.e CertBST.e)) (CertBST.n 77386 268433 (CertBST.n 77345 537372 CertBST.e CertBST.e) (CertBST.n 77537 573771 CertBST.e CertBST.e))) (CertBST.n 78133 571890 (CertBST.n 78047 262911 (CertBST.n 77991 421190 (CertBST.n 77678 373967 CertBST.e CertBST.e) CertBST.e) (CertBST.n 78099 272096 CertBST.e CertBST.e)) (CertBST.n 78239 216029 (CertBST.n 78206 282414 CertBST.e CertBST.e) (CertBST.n 78323 542014 CertBST.e CertBST.e)))) (CertBST.n 79191 430694 (CertBST.n 79131 546392 (CertBST.n 78475 377421 (CertBST.n 78450 563882 (CertBST.n 78439 269841 CertBST.e CertBST.e) CertBST.e) (CertBST.n 78938 207306 CertBST.e CertBST.e)) (CertBST.n 79157 572979 (CertBST.n 79138 390357 CertBST.e CertBST.e) (CertBST.n 79177 574838 CertBST.e CertBST.e))) (CertBST.n 79438 567930 (CertBST.n 79310 277541 (CertBST.n 79285 493350 (CertBST.n 79230 423984 CertBST.e CertBST.e) CertBST.e) (CertBST.n 79367 394625 CertBST.e CertBST.e)) (CertBST.n 79726 561374 (CertBST.n 79447 424490 CertBST.e CertBST.e) (CertBST.n 79751 285032 CertBST.e CertBST.e)))))) (CertBST.n 81157 538065 (CertBST.n 80250 552717 (CertBST.n 80147 546150 (CertBST.n 80077 574563 (CertBST.n 80069 284889 (CertBST.n 79998 565884 (CertBST.n 79947 546062 CertBST.e CertBST.e) CertBST.e) (CertBST.n 80073 429726 CertBST.e CertBST.e)) (CertBST.n 80097 242451 (CertBST.n 80081 528858 CertBST.e CertBST.e) (CertBST.n 80113 387288 CertBST.e CertBST.e))) (CertBST.n 80222 267432 (CertBST.n 80190 561495 (CertBST.n 80181 574068 (CertBST.n 80170 281919 CertBST.e CertBST.e) CertBST.e) (CertBST.n 80206 412269 CertBST.e CertBST.e)) (CertBST.n 80242 407880 (CertBST.n 80238 557106 CertBST.e CertBST.e) (CertBST.n 80246 263043 CertBST.e CertBST.e)))) (CertBST.n 80551 390401 (CertBST.n 80318 416658 (CertBST.n 80255 548328 (CertBST.n 80254 3212 (CertBST.n 80253 403491 CertBST.e CertBST.e) CertBST.e) (CertBST.n 80301 285681 CertBST.e CertBST.e)) (CertBST.n 80489 563508 (CertBST.n 80382 271821 CertBST.e CertBST.e) (CertBST.n 80510 421047 CertBST.e CertBST.e))) (CertBST.n 80949 260436 (CertBST.n 80829 403469 (CertBST.n 80766 276210 (CertBST.n 80602 211299 CertBST.e CertBST.e) CertBST.e) (CertBST.n 80865 280874 CertBST.e CertBST.e)) (CertBST.n 81042 561396 (CertBST.n 81002 508926 CertBST.e CertBST.e) (CertBST.n 81051 286176 CertBST.e CertBST.e))))) (CertBST.n 81441 395802 (CertBST.n 81226 280654 (CertBST.n 81206 529287 (CertBST.n 81201 247269 (CertBST.n 81189 251658 (CertBST.n 81173 393228 CertBST.e CertBST.e) CertBST.e) (CertBST.n 81205 4323 CertBST.e CertBST.e)) (CertBST.n 81209 533676 (CertBST.n 81207 384450 CertBST.e CertBST.e) (CertBST.n 81213 388839 CertBST.e CertBST.e))) (CertBST.n 81374 276045 (CertBST.n 81326 528638 (CertBST.n 81278 568821 (CertBST.n 81269 256047 CertBST.e CertBST.e) CertBST.e) (CertBST.n 81333 397617 CertBST.e CertBST.e)) (CertBST.n 81397 542454 (CertBST.n 81389 572264 CertBST.e CertBST.e) (CertBST.n 81421 574442 CertBST.e CertBST.e)))) (CertBST.n 82357 202587 (CertBST.n 81695 255299 (CertBST.n 81625 428340 (CertBST.n 81582 545996 (CertBST.n 81461 546843 CertBST.e CertBST.e) CertBST.e) (CertBST.n 81662 252153 CertBST.e CertBST.e)) (CertBST.n 81851 546128 (CertBST.n 81717 402006 CertBST.e CertBST.e) (CertBST.n 82245 250877 CertBST.e CertBST.e))) (CertBST.n 82551 267278 (CertBST.n 82393 424050 (CertBST.n 82386 221540 (CertBST.n 82358 538439 CertBST.e CertBST.e) CertBST.e) (CertBST.n 82535 551859 CertBST.e CertBST.e)) (CertBST.n 82611 386100 (CertBST.n 82570 431090 CertBST.e CertBST.e) (CertBST.n 82671 263219 CertBST.e CertBST.e)))))))
private def certSub7 : CertBST := (CertBST.n 86827 536976 (CertBST.n 84638 424380 (CertBST.n 83389 201630 (CertBST.n 83333 203775 (CertBST.n 83253 201564 (CertBST.n 83197 258500 (CertBST.n 83125 202620 (CertBST.n 83094 280808 CertBST.e CertBST.e) CertBST.e) (CertBST.n 83209 516626 CertBST.e CertBST.e)) (CertBST.n 83297 225951 (CertBST.n 83263 565598 CertBST.e CertBST.e) (CertBST.n 83317 203742 CertBST.e CertBST.e))) (CertBST.n 83381 1518 (CertBST.n 83366 426393 (CertBST.n 83365 202686 (CertBST.n 83349 201597 CertBST.e CertBST.e) CertBST.e) (CertBST.n 83377 202719 CertBST.e CertBST.e)) (CertBST.n 83383 368247 (CertBST.n 83382 513084 CertBST.e CertBST.e) (CertBST.n 83385 203808 CertBST.e CertBST.e)))) (CertBST.n 83806 404712 (CertBST.n 83569 412434 (CertBST.n 83493 557348 (CertBST.n 83445 202653 (CertBST.n 83435 560505 CertBST.e CertBST.e) CertBST.e) (CertBST.n 83534 285912 CertBST.e CertBST.e)) (CertBST.n 83637 203709 (CertBST.n 83633 555456 CertBST.e CertBST.e) (CertBST.n 83693 281655 CertBST.e CertBST.e))) (CertBST.n 84266 431145 (CertBST.n 84102 541860 (CertBST.n 83893 201531 (CertBST.n 83851 420233 CertBST.e CertBST.e) CertBST.e) (CertBST.n 84206 532961 CertBST.e CertBST.e)) (CertBST.n 84531 409068 (CertBST.n 84405 203676 CertBST.e CertBST.e) (CertBST.n 84569 429836 CertBST.e CertBST.e))))) (CertBST.n 85715 264264 (CertBST.n 85206 543092 (CertBST.n 84889 547481 (CertBST.n 84699 380490 (CertBST.n 84677 555203 (CertBST.n 84647 382800 CertBST.e CertBST.e) CertBST.e) (CertBST.n 84731 422004 CertBST.e CertBST.e)) (CertBST.n 85093 537658 (CertBST.n 84945 406692 CertBST.e CertBST.e) (CertBST.n 85138 276111 CertBST.e CertBST.e))) (CertBST.n 85510 242198 (CertBST.n 85479 378290 (CertBST.n 85429 201498 (CertBST.n 85347 555423 CertBST.e CertBST.e) CertBST.e) (CertBST.n 85503 246521 CertBST.e CertBST.e)) (CertBST.n 85713 409101 (CertBST.n 85606 271634 CertBST.e CertBST.e) (CertBST.n 85714 550671 CertBST.e CertBST.e)))) (CertBST.n 86369 221562 (CertBST.n 85959 265408 (CertBST.n 85923 430034 (CertBST.n 85910 556116 (CertBST.n 85823 564608 CertBST.e CertBST.e) CertBST.e) (CertBST.n 85951 557293 CertBST.e CertBST.e)) (CertBST.n 86197 512259 (CertBST.n 86139 285230 CertBST.e CertBST.e) (CertBST.n 86289 255607 CertBST.e CertBST.e))) (CertBST.n 86686 564828 (CertBST.n 86575 529793 (CertBST.n 86546 267707 (CertBST.n 86453 347424 CertBST.e CertBST.e) CertBST.e) (CertBST.n 86631 407022 CertBST.e CertBST.e)) (CertBST.n 86749 548570 (CertBST.n 86695 519981 CertBST.e CertBST.e) (CertBST.n 86819 543059 CertBST.e CertBST.e)))))) (CertBST.n 87698 220418 (CertBST.n 87405 490413 (CertBST.n 87329 212784 (CertBST.n 87221 347457 (CertBST.n 87137 217173 (CertBST.n 86971 574343 (CertBST.n 86933 573749 CertBST.e CertBST.e) CertBST.e) (CertBST.n 87145 256454 CertBST.e CertBST.e)) (CertBST.n 87283 280379 (CertBST.n 87275 250151 CertBST.e CertBST.e) (CertBST.n 87325 539495 CertBST.e CertBST.e))) (CertBST.n 87395 381546 (CertBST.n 87393 2618 (CertBST.n 87377 494802 (CertBST.n 87349 346401 CertBST.e CertBST.e) CertBST.e) (CertBST.n 87394 526383 CertBST.e CertBST.e)) (CertBST.n 87401 345576 (CertBST.n 87397 204006 CertBST.e CertBST.e) (CertBST.n 87402 251966 CertBST.e CertBST.e)))) (CertBST.n 87477 2607 (CertBST.n 87445 346434 (CertBST.n 87429 345345 (CertBST.n 87413 345312 (CertBST.n 87409 208395 CertBST.e CertBST.e) CertBST.e) (CertBST.n 87433 537383 CertBST.e CertBST.e)) (CertBST.n 87461 347523 (CertBST.n 87457 499191 CertBST.e CertBST.e) (CertBST.n 87473 347556 CertBST.e CertBST.e))) (CertBST.n 87521 354354 (CertBST.n 87481 345378 (CertBST.n 87479 367158 (CertBST.n 87478 511995 CertBST.e CertBST.e) CertBST.e) (CertBST.n 87485 346467 CertBST.e CertBST.e)) (CertBST.n 87649 503580 (CertBST.n 87541 347490 CertBST.e CertBST.e) (CertBST.n 87659 417494 CertBST.e CertBST.e))))) (CertBST.n 88429 224400 (CertBST.n 87989 346368 (CertBST.n 87905 358743 (CertBST.n 87733 345279 (CertBST.n 87719 233574 (CertBST.n 87710 278421 CertBST.e CertBST.e) CertBST.e) (CertBST.n 87895 542949 CertBST.e CertBST.e)) (CertBST.n 87927 263263 (CertBST.n 87918 530739 CertBST.e CertBST.e) (CertBST.n 87942 232485 CertBST.e CertBST.e))) (CertBST.n 88266 260337 (CertBST.n 88222 574860 (CertBST.n 88171 276639 (CertBST.n 88134 221529 CertBST.e CertBST.e) CertBST.e) (CertBST.n 88231 515592 CertBST.e CertBST.e)) (CertBST.n 88399 394779 (CertBST.n 88366 413468 CertBST.e CertBST.e) (CertBST.n 88417 507969 CertBST.e CertBST.e)))) (CertBST.n 88653 282546 (CertBST.n 88531 416845 (CertBST.n 88487 229185 (CertBST.n 88478 285186 (CertBST.n 88447 568964 CertBST.e CertBST.e) CertBST.e) (CertBST.n 88501 345246 CertBST.e CertBST.e)) (CertBST.n 88615 511203 (CertBST.n 88606 570471 CertBST.e CertBST.e) (CertBST.n 88627 249909 CertBST.e CertBST.e))) (CertBST.n 88722 272019 (CertBST.n 88711 506814 (CertBST.n 88679 224796 (CertBST.n 88670 280797 CertBST.e CertBST.e) CertBST.e) (CertBST.n 88718 421245 CertBST.e CertBST.e)) (CertBST.n 88727 220407 (CertBST.n 88726 561693 CertBST.e CertBST.e) (CertBST.n 88730 416856 CertBST.e CertBST.e)))))))
private def certSub8 : CertBST := (CertBST.n 91051 558822 (CertBST.n 90533 484704 (CertBST.n 89337 232364 (CertBST.n 88759 365244 (CertBST.n 88742 356466 (CertBST.n 88739 360855 (CertBST.n 88735 412467 (CertBST.n 88734 1936 CertBST.e CertBST.e) CertBST.e) (CertBST.n 88741 498036 CertBST.e CertBST.e)) (CertBST.n 88750 276408 (CertBST.n 88747 216018 (CertBST.n 88743 3773 CertBST.e CertBST.e) CertBST.e) (CertBST.n 88751 502425 CertBST.e CertBST.e))) (CertBST.n 88990 430023 (CertBST.n 88807 369633 (CertBST.n 88798 425634 (CertBST.n 88766 566082 CertBST.e CertBST.e) CertBST.e) (CertBST.n 88910 261074 CertBST.e CertBST.e)) (CertBST.n 89259 554741 (CertBST.n 88999 374022 CertBST.e CertBST.e) (CertBST.n 89269 428780 CertBST.e CertBST.e)))) (CertBST.n 90003 267542 (CertBST.n 89758 419991 (CertBST.n 89525 346335 (CertBST.n 89441 363132 (CertBST.n 89437 503514 CertBST.e CertBST.e) CertBST.e) (CertBST.n 89633 255354 CertBST.e CertBST.e)) (CertBST.n 89894 412412 (CertBST.n 89767 378411 CertBST.e CertBST.e) (CertBST.n 89967 353958 CertBST.e CertBST.e))) (CertBST.n 90421 486849 (CertBST.n 90335 412478 (CertBST.n 90293 484638 (CertBST.n 90037 539561 CertBST.e CertBST.e) CertBST.e) (CertBST.n 90411 538131 CertBST.e CertBST.e)) (CertBST.n 90501 485793 (CertBST.n 90485 485760 CertBST.e CertBST.e) (CertBST.n 90517 486882 CertBST.e CertBST.e))))) (CertBST.n 90693 531036 (CertBST.n 90557 486915 (CertBST.n 90549 3663 (CertBST.n 90543 569580 (CertBST.n 90542 424743 (CertBST.n 90541 279906 CertBST.e CertBST.e) CertBST.e) (CertBST.n 90545 484737 CertBST.e CertBST.e)) (CertBST.n 90551 486948 (CertBST.n 90550 485859 CertBST.e CertBST.e) (CertBST.n 90553 485826 CertBST.e CertBST.e))) (CertBST.n 90642 245652 (CertBST.n 90630 241263 (CertBST.n 90613 484671 (CertBST.n 90566 574904 CertBST.e CertBST.e) CertBST.e) (CertBST.n 90638 530937 CertBST.e CertBST.e)) (CertBST.n 90667 539220 (CertBST.n 90658 390489 CertBST.e CertBST.e) (CertBST.n 90674 535326 CertBST.e CertBST.e)))) (CertBST.n 90923 4059 (CertBST.n 90915 550044 (CertBST.n 90891 554433 (CertBST.n 90805 485727 (CertBST.n 90727 265452 CertBST.e CertBST.e) CertBST.e) (CertBST.n 90907 268026 CertBST.e CertBST.e)) (CertBST.n 90921 545655 (CertBST.n 90919 263637 CertBST.e CertBST.e) (CertBST.n 90922 404085 CertBST.e CertBST.e))) (CertBST.n 90953 425546 (CertBST.n 90939 412863 (CertBST.n 90927 408474 (CertBST.n 90926 421949 CertBST.e CertBST.e) CertBST.e) (CertBST.n 90941 265056 CertBST.e CertBST.e)) (CertBST.n 90987 417252 (CertBST.n 90954 573320 CertBST.e CertBST.e) (CertBST.n 90997 273878 CertBST.e CertBST.e)))))) (CertBST.n 91525 3927 (CertBST.n 91413 380094 (CertBST.n 91301 480315 (CertBST.n 91253 481371 (CertBST.n 91189 482460 (CertBST.n 91115 272415 (CertBST.n 91061 486816 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91239 491546 CertBST.e CertBST.e)) (CertBST.n 91285 482493 (CertBST.n 91269 481404 CertBST.e CertBST.e) (CertBST.n 91287 557260 CertBST.e CertBST.e))) (CertBST.n 91321 481437 (CertBST.n 91318 481470 (CertBST.n 91317 3630 (CertBST.n 91313 480348 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91319 482559 CertBST.e CertBST.e)) (CertBST.n 91381 480282 (CertBST.n 91325 482526 CertBST.e CertBST.e) (CertBST.n 91411 522038 CertBST.e CertBST.e)))) (CertBST.n 91477 524931 (CertBST.n 91447 380160 (CertBST.n 91445 2871 (CertBST.n 91441 381216 (CertBST.n 91429 381183 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91446 382338 CertBST.e CertBST.e)) (CertBST.n 91453 380127 (CertBST.n 91449 382305 CertBST.e CertBST.e) (CertBST.n 91461 523842 CertBST.e CertBST.e))) (CertBST.n 91510 523908 (CertBST.n 91505 526053 (CertBST.n 91493 526020 (CertBST.n 91489 512358 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91509 3960 CertBST.e CertBST.e)) (CertBST.n 91513 523875 (CertBST.n 91511 524997 CertBST.e CertBST.e) (CertBST.n 91517 524964 CertBST.e CertBST.e))))) (CertBST.n 91570 228723 (CertBST.n 91545 377916 (CertBST.n 91537 376827 (CertBST.n 91529 519486 (CertBST.n 91527 520608 (CertBST.n 91526 519519 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91533 520575 CertBST.e CertBST.e)) (CertBST.n 91542 377949 (CertBST.n 91541 2838 CertBST.e CertBST.e) (CertBST.n 91543 375771 CertBST.e CertBST.e))) (CertBST.n 91559 234201 (CertBST.n 91557 1749 (CertBST.n 91553 231990 (CertBST.n 91549 375738 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91558 233112 CertBST.e CertBST.e)) (CertBST.n 91565 234168 (CertBST.n 91561 233079 CertBST.e CertBST.e) (CertBST.n 91569 1716 CertBST.e CertBST.e)))) (CertBST.n 91582 373560 (CertBST.n 91577 3894 (CertBST.n 91574 3861 (CertBST.n 91573 11 (CertBST.n 91571 229812 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91575 2772 CertBST.e CertBST.e)) (CertBST.n 91579 516219 (CertBST.n 91578 515130 CertBST.e CertBST.e) (CertBST.n 91581 2805 CertBST.e CertBST.e))) (CertBST.n 91633 236379 (CertBST.n 91605 238524 (CertBST.n 91589 237435 (CertBST.n 91583 371382 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91621 236346 CertBST.e CertBST.e)) (CertBST.n 91638 237501 (CertBST.n 91637 1782 CertBST.e CertBST.e) (CertBST.n 91639 238590 CertBST.e CertBST.e)))))))
private def certSub9 : CertBST := (CertBST.n 93617 198330 (CertBST.n 92533 340923 (CertBST.n 91957 192786 (CertBST.n 91814 507903 (CertBST.n 91765 336534 (CertBST.n 91701 337623 (CertBST.n 91669 530783 (CertBST.n 91645 238557 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91762 561330 CertBST.e CertBST.e)) (CertBST.n 91797 337656 (CertBST.n 91781 336567 CertBST.e CertBST.e) (CertBST.n 91813 338745 CertBST.e CertBST.e))) (CertBST.n 91833 336600 (CertBST.n 91830 336633 (CertBST.n 91829 2541 (CertBST.n 91825 338778 CertBST.e CertBST.e) CertBST.e) (CertBST.n 91831 337722 CertBST.e CertBST.e)) (CertBST.n 91893 338712 (CertBST.n 91837 337689 CertBST.e CertBST.e) (CertBST.n 91947 539187 CertBST.e CertBST.e)))) (CertBST.n 92087 192885 (CertBST.n 92077 276452 (CertBST.n 92053 192819 (CertBST.n 92037 194997 (CertBST.n 92021 194964 CertBST.e CertBST.e) CertBST.e) (CertBST.n 92069 193908 CertBST.e CertBST.e)) (CertBST.n 92085 1452 (CertBST.n 92081 193941 CertBST.e CertBST.e) (CertBST.n 92086 195063 CertBST.e CertBST.e))) (CertBST.n 92341 343068 (CertBST.n 92149 193875 (CertBST.n 92093 192852 (CertBST.n 92089 195030 CertBST.e CertBST.e) CertBST.e) (CertBST.n 92274 238029 CertBST.e CertBST.e)) (CertBST.n 92469 342012 (CertBST.n 92373 223641 CertBST.e CertBST.e) (CertBST.n 92470 415338 CertBST.e CertBST.e))))) (CertBST.n 93074 272008 (CertBST.n 92605 342078 (CertBST.n 92597 2574 (CertBST.n 92581 343134 (CertBST.n 92565 342045 (CertBST.n 92549 340956 CertBST.e CertBST.e) CertBST.e) (CertBST.n 92593 343167 CertBST.e CertBST.e)) (CertBST.n 92599 342111 (CertBST.n 92598 341022 CertBST.e CertBST.e) (CertBST.n 92601 340989 CertBST.e CertBST.e))) (CertBST.n 92839 237963 (CertBST.n 92697 403293 (CertBST.n 92661 343101 (CertBST.n 92642 430584 CertBST.e CertBST.e) CertBST.e) (CertBST.n 92830 282810 CertBST.e CertBST.e)) (CertBST.n 92927 400125 (CertBST.n 92853 340890 CertBST.e CertBST.e) (CertBST.n 92971 538098 CertBST.e CertBST.e)))) (CertBST.n 93438 384923 (CertBST.n 93158 346709 (CertBST.n 93142 276320 (CertBST.n 93109 341979 (CertBST.n 93083 570449 CertBST.e CertBST.e) CertBST.e) (CertBST.n 93147 403337 CertBST.e CertBST.e)) (CertBST.n 93363 268301 (CertBST.n 93263 260370 CertBST.e CertBST.e) (CertBST.n 93365 198231 CertBST.e CertBST.e))) (CertBST.n 93578 569239 (CertBST.n 93557 199353 (CertBST.n 93493 197175 (CertBST.n 93471 555137 CertBST.e CertBST.e) CertBST.e) (CertBST.n 93573 199386 CertBST.e CertBST.e)) (CertBST.n 93595 278256 (CertBST.n 93589 197208 CertBST.e CertBST.e) (CertBST.n 93605 198297 CertBST.e CertBST.e)))))) (CertBST.n 95019 539154 (CertBST.n 94567 543081 (CertBST.n 93779 546359 (CertBST.n 93629 197241 (CertBST.n 93623 197274 (CertBST.n 93622 199452 (CertBST.n 93621 1485 CertBST.e CertBST.e) CertBST.e) (CertBST.n 93625 199419 CertBST.e CertBST.e)) (CertBST.n 93685 198264 (CertBST.n 93682 408881 CertBST.e CertBST.e) (CertBST.n 93778 537405 CertBST.e CertBST.e))) (CertBST.n 94133 197142 (CertBST.n 93995 537009 (CertBST.n 93877 199320 (CertBST.n 93829 399168 CertBST.e CertBST.e) CertBST.e) (CertBST.n 94013 404855 CertBST.e CertBST.e)) (CertBST.n 94358 512303 (CertBST.n 94311 398244 CertBST.e CertBST.e) (CertBST.n 94473 259688 CertBST.e CertBST.e)))) (CertBST.n 94819 280599 (CertBST.n 94759 252285 (CertBST.n 94645 488994 (CertBST.n 94633 420134 (CertBST.n 94603 543884 CertBST.e CertBST.e) CertBST.e) (CertBST.n 94667 378510 CertBST.e CertBST.e)) (CertBST.n 94791 429825 (CertBST.n 94781 393866 CertBST.e CertBST.e) (CertBST.n 94807 574662 CertBST.e CertBST.e))) (CertBST.n 94831 425436 (CertBST.n 94823 2992 (CertBST.n 94822 428967 (CertBST.n 94821 573804 CertBST.e CertBST.e) CertBST.e) (CertBST.n 94827 570273 CertBST.e CertBST.e)) (CertBST.n 94887 538692 (CertBST.n 94839 284988 CertBST.e CertBST.e) (CertBST.n 94951 393855 CertBST.e CertBST.e))))) (CertBST.n 95670 510906 (CertBST.n 95522 245520 (CertBST.n 95202 393899 (CertBST.n 95094 285780 (CertBST.n 95082 426668 (CertBST.n 95079 256674 CertBST.e CertBST.e) CertBST.e) (CertBST.n 95129 570328 CertBST.e CertBST.e)) (CertBST.n 95413 489027 (CertBST.n 95303 259952 CertBST.e CertBST.e) (CertBST.n 95499 560615 CertBST.e CertBST.e))) (CertBST.n 95637 491271 (CertBST.n 95605 490149 (CertBST.n 95585 367521 (CertBST.n 95541 491238 CertBST.e CertBST.e) CertBST.e) (CertBST.n 95621 490182 CertBST.e CertBST.e)) (CertBST.n 95665 489126 (CertBST.n 95653 489093 CertBST.e CertBST.e) (CertBST.n 95669 3696 CertBST.e CertBST.e)))) (CertBST.n 95866 407825 (CertBST.n 95709 229130 (CertBST.n 95677 491304 (CertBST.n 95673 490215 (CertBST.n 95671 369336 CertBST.e CertBST.e) CertBST.e) (CertBST.n 95694 263934 CertBST.e CertBST.e)) (CertBST.n 95733 489060 (CertBST.n 95727 408089 CertBST.e CertBST.e) (CertBST.n 95847 261063 CertBST.e CertBST.e))) (CertBST.n 96181 491205 (CertBST.n 96133 255233 (CertBST.n 96061 359777 (CertBST.n 95925 490116 CertBST.e CertBST.e) CertBST.e) (CertBST.n 96165 355443 CertBST.e CertBST.e)) (CertBST.n 96378 570339 (CertBST.n 96247 271755 CertBST.e CertBST.e) (CertBST.n 96407 560549 CertBST.e CertBST.e)))))))
private def certSub10 : CertBST := (CertBST.n 101083 255222 (CertBST.n 99761 555555 (CertBST.n 97625 532928 (CertBST.n 96986 210210 (CertBST.n 96693 490083 (CertBST.n 96638 385935 (CertBST.n 96617 285164 (CertBST.n 96478 412082 CertBST.e CertBST.e) CertBST.e) (CertBST.n 96657 557381 CertBST.e CertBST.e)) (CertBST.n 96926 569217 (CertBST.n 96871 402633 CertBST.e CertBST.e) (CertBST.n 96935 524370 CertBST.e CertBST.e))) (CertBST.n 97446 287243 (CertBST.n 97386 219252 (CertBST.n 97327 499169 (CertBST.n 97221 287100 CertBST.e CertBST.e) CertBST.e) (CertBST.n 97401 422345 CertBST.e CertBST.e)) (CertBST.n 97502 408155 (CertBST.n 97467 391358 CertBST.e CertBST.e) (CertBST.n 97589 574002 CertBST.e CertBST.e)))) (CertBST.n 98166 431189 (CertBST.n 98009 286770 (CertBST.n 97869 236874 (CertBST.n 97809 428747 (CertBST.n 97717 491172 CertBST.e CertBST.e) CertBST.e) (CertBST.n 97895 547470 CertBST.e CertBST.e)) (CertBST.n 98107 278663 (CertBST.n 98046 538560 CertBST.e CertBST.e) (CertBST.n 98141 412379 CertBST.e CertBST.e))) (CertBST.n 99505 556644 (CertBST.n 99067 268389 (CertBST.n 98810 425678 (CertBST.n 98175 404833 CertBST.e CertBST.e) CertBST.e) (CertBST.n 99198 504603 CertBST.e CertBST.e)) (CertBST.n 99530 525261 (CertBST.n 99518 275990 CertBST.e CertBST.e) (CertBST.n 99743 547085 CertBST.e CertBST.e))))) (CertBST.n 100199 283019 (CertBST.n 100017 4191 (CertBST.n 99918 430749 (CertBST.n 99889 243012 (CertBST.n 99781 416933 (CertBST.n 99765 350691 CertBST.e CertBST.e) CertBST.e) (CertBST.n 99891 225830 CertBST.e CertBST.e)) (CertBST.n 99985 430287 (CertBST.n 99953 384582 CertBST.e CertBST.e) (CertBST.n 100001 285450 CertBST.e CertBST.e))) (CertBST.n 100029 567468 (CertBST.n 100021 281061 (CertBST.n 100019 421509 (CertBST.n 100018 563079 CertBST.e CertBST.e) CertBST.e) (CertBST.n 100025 425898 CertBST.e CertBST.e)) (CertBST.n 100091 413226 (CertBST.n 100081 529419 CertBST.e CertBST.e) (CertBST.n 100183 415316 CertBST.e CertBST.e)))) (CertBST.n 100863 515537 (CertBST.n 100603 264000 (CertBST.n 100525 268785 (CertBST.n 100273 554466 (CertBST.n 100230 372933 CertBST.e CertBST.e) CertBST.e) (CertBST.n 100601 516615 CertBST.e CertBST.e)) (CertBST.n 100775 259875 (CertBST.n 100650 572715 CertBST.e CertBST.e) (CertBST.n 100859 408837 CertBST.e CertBST.e))) (CertBST.n 101041 555522 (CertBST.n 100987 259611 (CertBST.n 100975 258874 (CertBST.n 100923 404448 CertBST.e CertBST.e) CertBST.e) (CertBST.n 100989 274098 CertBST.e CertBST.e)) (CertBST.n 101067 400059 (CertBST.n 101051 546018 CertBST.e CertBST.e) (CertBST.n 101082 210243 CertBST.e CertBST.e)))))) (CertBST.n 103022 225984 (CertBST.n 101623 256278 (CertBST.n 101266 267597 (CertBST.n 101113 247896 (CertBST.n 101107 250833 (CertBST.n 101106 489324 (CertBST.n 101099 541629 CertBST.e CertBST.e) CertBST.e) (CertBST.n 101111 395670 CertBST.e CertBST.e)) (CertBST.n 101115 4070 (CertBST.n 101114 534303 CertBST.e CertBST.e) (CertBST.n 101119 537240 CertBST.e CertBST.e))) (CertBST.n 101482 380589 (CertBST.n 101445 564883 (CertBST.n 101371 550407 (CertBST.n 101318 566126 CertBST.e CertBST.e) CertBST.e) (CertBST.n 101455 258225 CertBST.e CertBST.e)) (CertBST.n 101563 264407 (CertBST.n 101522 420948 CertBST.e CertBST.e) (CertBST.n 101579 573551 CertBST.e CertBST.e)))) (CertBST.n 102294 411279 (CertBST.n 102139 554796 (CertBST.n 102053 572462 (CertBST.n 101718 564872 (CertBST.n 101658 428846 CertBST.e CertBST.e) CertBST.e) (CertBST.n 102065 556611 CertBST.e CertBST.e)) (CertBST.n 102245 413512 (CertBST.n 102197 410960 CertBST.e CertBST.e) (CertBST.n 102253 238920 CertBST.e CertBST.e))) (CertBST.n 102755 278223 (CertBST.n 102681 395846 (CertBST.n 102522 555797 (CertBST.n 102359 241230 CertBST.e CertBST.e) CertBST.e) (CertBST.n 102742 559097 CertBST.e CertBST.e)) (CertBST.n 102987 286286 (CertBST.n 102901 574464 CertBST.e CertBST.e) (CertBST.n 102989 233673 CertBST.e CertBST.e))))) (CertBST.n 103814 508992 (CertBST.n 103347 538659 (CertBST.n 103307 389433 (CertBST.n 103302 368544 (CertBST.n 103167 404558 (CertBST.n 103091 281897 CertBST.e CertBST.e) CertBST.e) (CertBST.n 103303 247863 CertBST.e CertBST.e)) (CertBST.n 103315 252252 (CertBST.n 103311 534270 CertBST.e CertBST.e) (CertBST.n 103331 393822 CertBST.e CertBST.e))) (CertBST.n 103658 282920 (CertBST.n 103558 219318 (CertBST.n 103406 271898 (CertBST.n 103353 415800 CertBST.e CertBST.e) CertBST.e) (CertBST.n 103654 399113 CertBST.e CertBST.e)) (CertBST.n 103777 516747 (CertBST.n 103703 417923 CertBST.e CertBST.e) (CertBST.n 103789 252340 CertBST.e CertBST.e)))) (CertBST.n 104150 364881 (CertBST.n 104055 422037 (CertBST.n 104027 230186 (CertBST.n 103863 541640 (CertBST.n 103861 349602 CertBST.e CertBST.e) CertBST.e) (CertBST.n 104038 573617 CertBST.e CertBST.e)) (CertBST.n 104113 554400 (CertBST.n 104070 364155 CertBST.e CertBST.e) (CertBST.n 104149 220044 CertBST.e CertBST.e))) (CertBST.n 104327 520971 (CertBST.n 104325 376134 (CertBST.n 104262 214929 (CertBST.n 104151 506451 CertBST.e CertBST.e) CertBST.e) (CertBST.n 104326 1595 CertBST.e CertBST.e)) (CertBST.n 104334 238953 (CertBST.n 104330 380523 CertBST.e CertBST.e) (CertBST.n 104342 355377 CertBST.e CertBST.e)))))))
private def certSub11 : CertBST := (CertBST.n 107958 511962 (CertBST.n 106073 539462 (CertBST.n 105178 211332 (CertBST.n 104783 249942 (CertBST.n 104445 421146 (CertBST.n 104390 359766 (CertBST.n 104374 210540 (CertBST.n 104358 500214 CertBST.e CertBST.e) CertBST.e) (CertBST.n 104409 286220 CertBST.e CertBST.e)) (CertBST.n 104750 573353 (CertBST.n 104555 543917 CertBST.e CertBST.e) (CertBST.n 104753 282975 CertBST.e CertBST.e))) (CertBST.n 104951 550814 (CertBST.n 104923 430056 (CertBST.n 104905 407715 (CertBST.n 104875 287408 CertBST.e CertBST.e) CertBST.e) (CertBST.n 104938 233508 CertBST.e CertBST.e)) (CertBST.n 105118 287199 (CertBST.n 105017 277442 CertBST.e CertBST.e) (CertBST.n 105127 369534 CertBST.e CertBST.e)))) (CertBST.n 105714 421168 (CertBST.n 105499 251251 (CertBST.n 105274 550506 (CertBST.n 105253 417450 (CertBST.n 105211 559185 CertBST.e CertBST.e) CertBST.e) (CertBST.n 105350 223707 CertBST.e CertBST.e)) (CertBST.n 105578 239019 (CertBST.n 105551 260403 CertBST.e CertBST.e) (CertBST.n 105673 393635 CertBST.e CertBST.e))) (CertBST.n 105821 358677 (CertBST.n 105802 573507 (CertBST.n 105779 426206 (CertBST.n 105725 507881 CertBST.e CertBST.e) CertBST.e) (CertBST.n 105805 246554 CertBST.e CertBST.e)) (CertBST.n 106017 400191 (CertBST.n 105902 280302 CertBST.e CertBST.e) (CertBST.n 106058 387101 CertBST.e CertBST.e))))) (CertBST.n 107151 547184 (CertBST.n 106834 390302 (CertBST.n 106377 570383 (CertBST.n 106351 355047 (CertBST.n 106207 390269 (CertBST.n 106158 412489 CertBST.e CertBST.e) CertBST.e) (CertBST.n 106374 513381 CertBST.e CertBST.e)) (CertBST.n 106481 263252 (CertBST.n 106409 207317 CertBST.e CertBST.e) (CertBST.n 106601 274153 CertBST.e CertBST.e))) (CertBST.n 107031 286121 (CertBST.n 106966 560186 (CertBST.n 106955 229251 (CertBST.n 106933 351813 CertBST.e CertBST.e) CertBST.e) (CertBST.n 107017 268400 CertBST.e CertBST.e)) (CertBST.n 107049 424589 (CertBST.n 107033 422257 CertBST.e CertBST.e) (CertBST.n 107054 411389 CertBST.e CertBST.e)))) (CertBST.n 107829 350790 (CertBST.n 107701 351846 (CertBST.n 107307 536943 (CertBST.n 107282 569459 (CertBST.n 107230 422279 CertBST.e CertBST.e) CertBST.e) (CertBST.n 107599 258258 CertBST.e CertBST.e)) (CertBST.n 107735 415382 (CertBST.n 107729 242297 CertBST.e CertBST.e) (CertBST.n 107751 287133 CertBST.e CertBST.e))) (CertBST.n 107925 350823 (CertBST.n 107893 349701 (CertBST.n 107858 529683 (CertBST.n 107845 541772 CertBST.e CertBST.e) CertBST.e) (CertBST.n 107909 349734 CertBST.e CertBST.e)) (CertBST.n 107953 229944 (CertBST.n 107941 351912 CertBST.e CertBST.e) (CertBST.n 107957 2640 CertBST.e CertBST.e)))))) (CertBST.n 109646 262482 (CertBST.n 108598 376200 (CertBST.n 108233 251999 (CertBST.n 108109 556160 (CertBST.n 107965 371514 (CertBST.n 107961 516351 (CertBST.n 107959 367125 CertBST.e CertBST.e) CertBST.e) (CertBST.n 108021 351879 CertBST.e CertBST.e)) (CertBST.n 108209 556578 (CertBST.n 108197 245564 CertBST.e CertBST.e) (CertBST.n 108213 349668 CertBST.e CertBST.e))) (CertBST.n 108426 534105 (CertBST.n 108422 228096 (CertBST.n 108314 567875 (CertBST.n 108287 411323 CertBST.e CertBST.e) CertBST.e) (CertBST.n 108425 389268 CertBST.e CertBST.e)) (CertBST.n 108469 350757 (CertBST.n 108427 247698 CertBST.e CertBST.e) (CertBST.n 108525 358688 CertBST.e CertBST.e)))) (CertBST.n 109127 551573 (CertBST.n 108841 216062 (CertBST.n 108782 428912 (CertBST.n 108630 424424 (CertBST.n 108623 259347 CertBST.e CertBST.e) CertBST.e) (CertBST.n 108786 264352 CertBST.e CertBST.e)) (CertBST.n 108981 349635 (CertBST.n 108969 256542 CertBST.e CertBST.e) (CertBST.n 108983 241065 CertBST.e CertBST.e))) (CertBST.n 109566 532917 (CertBST.n 109307 272778 (CertBST.n 109274 212421 (CertBST.n 109234 376299 CertBST.e CertBST.e) CertBST.e) (CertBST.n 109346 230307 CertBST.e CertBST.e)) (CertBST.n 109643 266871 (CertBST.n 109639 411708 CertBST.e CertBST.e) (CertBST.n 109645 407319 CertBST.e CertBST.e))))) (CertBST.n 110177 202961 (CertBST.n 109775 420486 (CertBST.n 109695 560934 (CertBST.n 109674 525426 (CertBST.n 109663 271260 (CertBST.n 109647 1947 CertBST.e CertBST.e) CertBST.e) (CertBST.n 109679 416097 CertBST.e CertBST.e)) (CertBST.n 109753 255596 (CertBST.n 109711 565323 CertBST.e CertBST.e) (CertBST.n 109757 277728 CertBST.e CertBST.e))) (CertBST.n 109965 413138 (CertBST.n 109903 280038 (CertBST.n 109898 269753 (CertBST.n 109794 393525 CertBST.e CertBST.e) CertBST.e) (CertBST.n 109946 273746 CertBST.e CertBST.e)) (CertBST.n 110005 350724 (CertBST.n 110003 413501 CertBST.e CertBST.e) (CertBST.n 110159 424875 CertBST.e CertBST.e)))) (CertBST.n 110938 394845 (CertBST.n 110507 552662 (CertBST.n 110367 416812 (CertBST.n 110353 394746 (CertBST.n 110262 225489 CertBST.e CertBST.e) CertBST.e) (CertBST.n 110415 569712 CertBST.e CertBST.e)) (CertBST.n 110585 229086 (CertBST.n 110567 399300 CertBST.e CertBST.e) (CertBST.n 110909 537999 CertBST.e CertBST.e))) (CertBST.n 111207 556248 (CertBST.n 111123 346698 (CertBST.n 111089 273119 (CertBST.n 111082 286880 CertBST.e CertBST.e) CertBST.e) (CertBST.n 111145 272723 CertBST.e CertBST.e)) (CertBST.n 111294 394955 (CertBST.n 111275 262955 CertBST.e CertBST.e) (CertBST.n 111317 419705 CertBST.e CertBST.e)))))))
private def certSub12 : CertBST := (CertBST.n 114167 287144 (CertBST.n 113354 521796 (CertBST.n 112426 250943 (CertBST.n 111906 535194 (CertBST.n 111725 560527 (CertBST.n 111713 428879 (CertBST.n 111479 535205 (CertBST.n 111443 565961 CertBST.e CertBST.e) CertBST.e) (CertBST.n 111722 234630 CertBST.e CertBST.e)) (CertBST.n 111865 280643 (CertBST.n 111807 276023 CertBST.e CertBST.e) (CertBST.n 111898 271942 CertBST.e CertBST.e))) (CertBST.n 112305 555489 (CertBST.n 112238 411048 (CertBST.n 112127 393569 (CertBST.n 112053 351780 CertBST.e CertBST.e) CertBST.e) (CertBST.n 112282 246620 CertBST.e CertBST.e)) (CertBST.n 112359 490457 (CertBST.n 112346 210276 CertBST.e CertBST.e) (CertBST.n 112403 272756 CertBST.e CertBST.e)))) (CertBST.n 113085 528660 (CertBST.n 112858 211398 (CertBST.n 112746 521037 (CertBST.n 112586 544005 (CertBST.n 112518 517770 CertBST.e CertBST.e) CertBST.e) (CertBST.n 112819 572748 CertBST.e CertBST.e)) (CertBST.n 112929 211673 (CertBST.n 112883 551474 CertBST.e CertBST.e) (CertBST.n 113022 530772 CertBST.e CertBST.e))) (CertBST.n 113210 430595 (CertBST.n 113178 210342 (CertBST.n 113114 210309 (CertBST.n 113097 355454 CertBST.e CertBST.e) CertBST.e) (CertBST.n 113189 537647 CertBST.e CertBST.e)) (CertBST.n 113249 559438 (CertBST.n 113242 211431 CertBST.e CertBST.e) (CertBST.n 113306 212520 CertBST.e CertBST.e))))) (CertBST.n 113738 221463 (CertBST.n 113403 417615 (CertBST.n 113371 513018 (CertBST.n 113369 368181 (CertBST.n 113366 372570 (CertBST.n 113362 227733 CertBST.e CertBST.e) CertBST.e) (CertBST.n 113370 1584 CertBST.e CertBST.e)) (CertBST.n 113386 376959 (CertBST.n 113374 517407 CertBST.e CertBST.e) (CertBST.n 113402 232122 CertBST.e CertBST.e))) (CertBST.n 113621 546370 (CertBST.n 113561 425249 (CertBST.n 113479 559284 (CertBST.n 113463 341220 CertBST.e CertBST.e) CertBST.e) (CertBST.n 113567 360822 CertBST.e CertBST.e)) (CertBST.n 113659 221496 (CertBST.n 113626 212487 CertBST.e CertBST.e) (CertBST.n 113735 278234 CertBST.e CertBST.e)))) (CertBST.n 113786 507870 (CertBST.n 113769 381645 (CertBST.n 113762 217074 (CertBST.n 113754 363033 (CertBST.n 113743 259314 CertBST.e CertBST.e) CertBST.e) (CertBST.n 113766 358644 CertBST.e CertBST.e)) (CertBST.n 113771 526482 (CertBST.n 113770 2717 CertBST.e CertBST.e) (CertBST.n 113774 503481 CertBST.e CertBST.e))) (CertBST.n 114026 516648 (CertBST.n 113947 259963 (CertBST.n 113898 225852 (CertBST.n 113834 367422 CertBST.e CertBST.e) CertBST.e) (CertBST.n 113973 572913 CertBST.e CertBST.e)) (CertBST.n 114127 417989 (CertBST.n 114069 412049 CertBST.e CertBST.e) (CertBST.n 114131 552904 CertBST.e CertBST.e)))))) (CertBST.n 116970 354332 (CertBST.n 116042 572484 (CertBST.n 115303 217151 (CertBST.n 114394 212454 (CertBST.n 114291 285747 (CertBST.n 114282 230241 (CertBST.n 114239 428483 CertBST.e CertBST.e) CertBST.e) (CertBST.n 114393 573177 CertBST.e CertBST.e)) (CertBST.n 114514 555830 (CertBST.n 114430 393723 CertBST.e CertBST.e) (CertBST.n 114538 371811 CertBST.e CertBST.e))) (CertBST.n 115863 364166 (CertBST.n 115797 273064 (CertBST.n 115785 529760 (CertBST.n 115606 280731 CertBST.e CertBST.e) CertBST.e) (CertBST.n 115821 431057 CertBST.e CertBST.e)) (CertBST.n 116002 385968 (CertBST.n 115947 422411 CertBST.e CertBST.e) (CertBST.n 116038 430914 CertBST.e CertBST.e)))) (CertBST.n 116302 572319 (CertBST.n 116149 205854 (CertBST.n 116066 251196 (CertBST.n 116050 537603 (CertBST.n 116046 286077 CertBST.e CertBST.e) CertBST.e) (CertBST.n 116082 396033 CertBST.e CertBST.e)) (CertBST.n 116198 533060 (CertBST.n 116150 525327 CertBST.e CertBST.e) (CertBST.n 116245 287375 CertBST.e CertBST.e))) (CertBST.n 116562 281501 (CertBST.n 116526 382602 (CertBST.n 116525 237765 (CertBST.n 116401 554367 CertBST.e CertBST.e) CertBST.e) (CertBST.n 116527 524172 CertBST.e CertBST.e)) (CertBST.n 116630 570405 (CertBST.n 116582 217206 CertBST.e CertBST.e) (CertBST.n 116706 567842 CertBST.e CertBST.e))))) (CertBST.n 118231 224774 (CertBST.n 117654 425568 (CertBST.n 117330 565697 (CertBST.n 117109 572286 (CertBST.n 117071 245553 (CertBST.n 117034 286308 CertBST.e CertBST.e) CertBST.e) (CertBST.n 117206 534039 CertBST.e CertBST.e)) (CertBST.n 117499 563574 (CertBST.n 117486 429660 CertBST.e CertBST.e) (CertBST.n 117565 360921 CertBST.e CertBST.e))) (CertBST.n 117998 402578 (CertBST.n 117906 565785 (CertBST.n 117755 267641 (CertBST.n 117714 556512 CertBST.e CertBST.e) CertBST.e) (CertBST.n 117910 276342 CertBST.e CertBST.e)) (CertBST.n 118111 277574 (CertBST.n 118109 354288 CertBST.e CertBST.e) (CertBST.n 118166 566016 CertBST.e CertBST.e)))) (CertBST.n 118614 271953 (CertBST.n 118521 546282 (CertBST.n 118463 420849 (CertBST.n 118422 421179 (CertBST.n 118243 557271 CertBST.e CertBST.e) CertBST.e) (CertBST.n 118489 425403 CertBST.e CertBST.e)) (CertBST.n 118550 561627 (CertBST.n 118526 247764 CertBST.e CertBST.e) (CertBST.n 118554 564696 CertBST.e CertBST.e))) (CertBST.n 118677 428835 (CertBST.n 118662 412401 (CertBST.n 118639 355080 (CertBST.n 118621 281556 CertBST.e CertBST.e) CertBST.e) (CertBST.n 118674 408012 CertBST.e CertBST.e)) (CertBST.n 118679 573672 (CertBST.n 118678 2002 CertBST.e CertBST.e) (CertBST.n 118682 263175 CertBST.e CertBST.e)))))))
private def certSub13 : CertBST := (CertBST.n 122223 354057 (CertBST.n 121159 560109 (CertBST.n 120098 241131 (CertBST.n 119663 356202 (CertBST.n 119119 386001 (CertBST.n 118710 557238 (CertBST.n 118703 267619 (CertBST.n 118694 267564 CertBST.e CertBST.e) CertBST.e) (CertBST.n 118742 416790 CertBST.e CertBST.e)) (CertBST.n 119318 536910 (CertBST.n 119133 236775 CertBST.e CertBST.e) (CertBST.n 119419 426602 CertBST.e CertBST.e))) (CertBST.n 119866 284966 (CertBST.n 119781 551837 (CertBST.n 119750 559064 (CertBST.n 119711 225863 CertBST.e CertBST.e) CertBST.e) (CertBST.n 119801 429803 CertBST.e CertBST.e)) (CertBST.n 119999 513315 (CertBST.n 119950 421982 CertBST.e CertBST.e) (CertBST.n 120015 252032 CertBST.e CertBST.e)))) (CertBST.n 120526 415536 (CertBST.n 120237 565070 (CertBST.n 120161 371910 (CertBST.n 120157 526449 (CertBST.n 120143 530838 CertBST.e CertBST.e) CertBST.e) (CertBST.n 120223 272030 CertBST.e CertBST.e)) (CertBST.n 120245 208032 (CertBST.n 120238 512237 CertBST.e CertBST.e) (CertBST.n 120358 221507 CertBST.e CertBST.e))) (CertBST.n 120721 572154 (CertBST.n 120687 354024 (CertBST.n 120615 394977 (CertBST.n 120595 538373 CertBST.e CertBST.e) CertBST.e) (CertBST.n 120710 377322 CertBST.e CertBST.e)) (CertBST.n 120958 406857 (CertBST.n 120911 428439 CertBST.e CertBST.e) (CertBST.n 121009 286055 CertBST.e CertBST.e))))) (CertBST.n 121711 355113 (CertBST.n 121227 208428 (CertBST.n 121181 381612 (CertBST.n 121166 412335 (CertBST.n 121165 557172 (CertBST.n 121163 415272 CertBST.e CertBST.e) CertBST.e) (CertBST.n 121167 3146 CertBST.e CertBST.e)) (CertBST.n 121199 564498 (CertBST.n 121183 419661 CertBST.e CertBST.e) (CertBST.n 121215 278091 CertBST.e CertBST.e))) (CertBST.n 121423 286869 (CertBST.n 121343 500258 (CertBST.n 121295 568887 (CertBST.n 121231 282480 CertBST.e CertBST.e) CertBST.e) (CertBST.n 121363 368522 CertBST.e CertBST.e)) (CertBST.n 121511 224697 (CertBST.n 121502 573606 CertBST.e CertBST.e) (CertBST.n 121679 573276 CertBST.e CertBST.e)))) (CertBST.n 122189 368445 (CertBST.n 121967 356235 (CertBST.n 121798 564542 (CertBST.n 121758 267212 (CertBST.n 121745 268664 CertBST.e CertBST.e) CertBST.e) (CertBST.n 121949 377223 CertBST.e CertBST.e)) (CertBST.n 122141 372834 (CertBST.n 121997 415767 CertBST.e CertBST.e) (CertBST.n 122170 269764 CertBST.e CertBST.e))) (CertBST.n 122205 2684 (CertBST.n 122197 239052 (CertBST.n 122193 380622 (CertBST.n 122191 241164 CertBST.e CertBST.e) CertBST.e) (CertBST.n 122201 525459 CertBST.e CertBST.e)) (CertBST.n 122207 234663 (CertBST.n 122206 376233 CertBST.e CertBST.e) (CertBST.n 122221 223608 CertBST.e CertBST.e)))))) (CertBST.n 123519 415679 (CertBST.n 122733 511929 (CertBST.n 122586 421278 (CertBST.n 122461 232386 (CertBST.n 122333 517671 (CertBST.n 122269 227997 (CertBST.n 122237 513282 CertBST.e CertBST.e) CertBST.e) (CertBST.n 122401 541761 CertBST.e CertBST.e)) (CertBST.n 122519 346665 (CertBST.n 122479 355146 CertBST.e CertBST.e) (CertBST.n 122585 280566 CertBST.e CertBST.e))) (CertBST.n 122719 234300 (CertBST.n 122703 520707 (CertBST.n 122671 355179 (CertBST.n 122622 534171 CertBST.e CertBST.e) CertBST.e) (CertBST.n 122717 522060 CertBST.e CertBST.e)) (CertBST.n 122727 516318 (CertBST.n 122723 229911 CertBST.e CertBST.e) (CertBST.n 122731 371481 CertBST.e CertBST.e)))) (CertBST.n 122863 354090 (CertBST.n 122774 429957 (CertBST.n 122745 267575 (CertBST.n 122735 2673 (CertBST.n 122734 367092 CertBST.e CertBST.e) CertBST.e) (CertBST.n 122751 375870 CertBST.e CertBST.e)) (CertBST.n 122794 429924 (CertBST.n 122791 429902 CertBST.e CertBST.e) (CertBST.n 122799 356268 CertBST.e CertBST.e))) (CertBST.n 123317 206976 (CertBST.n 123297 416779 (CertBST.n 123193 559592 (CertBST.n 123037 560153 CertBST.e CertBST.e) CertBST.e) (CertBST.n 123301 543125 CertBST.e CertBST.e)) (CertBST.n 123370 271887 (CertBST.n 123358 560637 CertBST.e CertBST.e) (CertBST.n 123445 280676 CertBST.e CertBST.e))))) (CertBST.n 124343 368214 (CertBST.n 124194 530805 (CertBST.n 124058 561759 (CertBST.n 123782 520080 (CertBST.n 123691 538032 (CertBST.n 123611 363110 CertBST.e CertBST.e) CertBST.e) (CertBST.n 123838 408144 CertBST.e CertBST.e)) (CertBST.n 124085 207009 (CertBST.n 124062 564575 CertBST.e CertBST.e) (CertBST.n 124133 399047 CertBST.e CertBST.e))) (CertBST.n 124325 207075 (CertBST.n 124293 208164 (CertBST.n 124277 208131 (CertBST.n 124213 205953 CertBST.e CertBST.e) CertBST.e) (CertBST.n 124309 205986 CertBST.e CertBST.e)) (CertBST.n 124341 1551 (CertBST.n 124337 227766 CertBST.e CertBST.e) (CertBST.n 124342 513051 CertBST.e CertBST.e)))) (CertBST.n 124765 250910 (CertBST.n 124535 394691 (CertBST.n 124405 207042 (CertBST.n 124349 372603 (CertBST.n 124345 517440 CertBST.e CertBST.e) CertBST.e) (CertBST.n 124514 568106 CertBST.e CertBST.e)) (CertBST.n 124559 428670 (CertBST.n 124558 568304 CertBST.e CertBST.e) (CertBST.n 124597 208098 CertBST.e CertBST.e))) (CertBST.n 125025 563827 (CertBST.n 124889 409156 (CertBST.n 124853 205920 (CertBST.n 124831 391688 CertBST.e CertBST.e) CertBST.e) (CertBST.n 124923 547151 CertBST.e CertBST.e)) (CertBST.n 125263 535227 (CertBST.n 125158 495902 CertBST.e CertBST.e) (CertBST.n 125365 208065 CertBST.e CertBST.e)))))))
private def certSub14 : CertBST := (CertBST.n 129523 429605 (CertBST.n 128289 552750 (CertBST.n 126831 356169 (CertBST.n 126389 205887 (CertBST.n 126050 508959 (CertBST.n 125895 282986 (CertBST.n 125887 429968 (CertBST.n 125502 564960 CertBST.e CertBST.e) CertBST.e) (CertBST.n 126031 259281 CertBST.e CertBST.e)) (CertBST.n 126301 212718 (CertBST.n 126262 368489 CertBST.e CertBST.e) (CertBST.n 126371 254518 CertBST.e CertBST.e))) (CertBST.n 126742 389169 (CertBST.n 126718 389334 (CertBST.n 126681 570240 (CertBST.n 126503 569261 CertBST.e CertBST.e) CertBST.e) (CertBST.n 126741 247599 CertBST.e CertBST.e)) (CertBST.n 126782 411455 (CertBST.n 126743 534006 CertBST.e CertBST.e) (CertBST.n 126818 569151 CertBST.e CertBST.e)))) (CertBST.n 127739 269819 (CertBST.n 127421 390368 (CertBST.n 127266 286836 (CertBST.n 126967 554708 (CertBST.n 126870 574794 CertBST.e CertBST.e) CertBST.e) (CertBST.n 127271 420035 CertBST.e CertBST.e)) (CertBST.n 127591 411411 (CertBST.n 127565 411422 CertBST.e CertBST.e) (CertBST.n 127705 421014 CertBST.e CertBST.e))) (CertBST.n 128133 258159 (CertBST.n 127846 528561 (CertBST.n 127825 420167 (CertBST.n 127742 243375 CertBST.e CertBST.e) CertBST.e) (CertBST.n 127923 421322 CertBST.e CertBST.e)) (CertBST.n 128251 407759 (CertBST.n 128214 275550 CertBST.e CertBST.e) (CertBST.n 128274 561528 CertBST.e CertBST.e))))) (CertBST.n 128687 544192 (CertBST.n 128354 278058 (CertBST.n 128302 557139 (CertBST.n 128294 267465 (CertBST.n 128291 263076 (CertBST.n 128290 3179 CertBST.e CertBST.e) CertBST.e) (CertBST.n 128298 412302 CertBST.e CertBST.e)) (CertBST.n 128333 412071 (CertBST.n 128306 271854 CertBST.e CertBST.e) (CertBST.n 128350 373923 CertBST.e CertBST.e))) (CertBST.n 128482 564465 (CertBST.n 128433 565730 (CertBST.n 128418 419628 (CertBST.n 128377 544137 CertBST.e CertBST.e) CertBST.e) (CertBST.n 128437 206943 CertBST.e CertBST.e)) (CertBST.n 128546 568854 (CertBST.n 128505 274274 CertBST.e CertBST.e) (CertBST.n 128678 287210 CertBST.e CertBST.e)))) (CertBST.n 129117 528605 (CertBST.n 128802 424017 (CertBST.n 128729 276177 (CertBST.n 128721 568997 (CertBST.n 128714 286946 CertBST.e CertBST.e) CertBST.e) (CertBST.n 128766 529782 CertBST.e CertBST.e)) (CertBST.n 128953 554829 (CertBST.n 128851 404745 CertBST.e CertBST.e) (CertBST.n 128987 223311 CertBST.e CertBST.e))) (CertBST.n 129314 573243 (CertBST.n 129279 387134 (CertBST.n 129234 286154 (CertBST.n 129211 247731 CertBST.e CertBST.e) CertBST.e) (CertBST.n 129303 407726 CertBST.e CertBST.e)) (CertBST.n 129359 390390 (CertBST.n 129325 284636 CertBST.e CertBST.e) (CertBST.n 129406 241098 CertBST.e CertBST.e)))))) (CertBST.n 130798 563442 (CertBST.n 130585 412236 (CertBST.n 130154 364089 (CertBST.n 129862 407011 (CertBST.n 129754 212388 (CertBST.n 129753 565851 (CertBST.n 129705 528704 CertBST.e CertBST.e) CertBST.e) (CertBST.n 129790 384945 CertBST.e CertBST.e)) (CertBST.n 130018 417549 (CertBST.n 129963 570207 CertBST.e CertBST.e) (CertBST.n 130142 411345 CertBST.e CertBST.e))) (CertBST.n 130357 571824 (CertBST.n 130302 285813 (CertBST.n 130265 271788 (CertBST.n 130191 573848 CertBST.e CertBST.e) CertBST.e) (CertBST.n 130338 428406 CertBST.e CertBST.e)) (CertBST.n 130521 416625 (CertBST.n 130397 499125 CertBST.e CertBST.e) (CertBST.n 130558 430650 CertBST.e CertBST.e)))) (CertBST.n 130766 421872 (CertBST.n 130713 557073 (CertBST.n 130649 267399 (CertBST.n 130622 426261 (CertBST.n 130613 281699 CertBST.e CertBST.e) CertBST.e) (CertBST.n 130686 281424 CertBST.e CertBST.e)) (CertBST.n 130750 567831 (CertBST.n 130739 385979 CertBST.e CertBST.e) (CertBST.n 130761 552684 CertBST.e CertBST.e))) (CertBST.n 130779 254232 (CertBST.n 130777 3245 (CertBST.n 130773 403458 (CertBST.n 130769 258621 CertBST.e CertBST.e) CertBST.e) (CertBST.n 130778 399069 CertBST.e CertBST.e)) (CertBST.n 130782 277035 (CertBST.n 130781 548295 CertBST.e CertBST.e) (CertBST.n 130793 407847 CertBST.e CertBST.e))))) (CertBST.n 280177 416823 (CertBST.n 130927 353991 (CertBST.n 130813 413094 (CertBST.n 130809 263010 (CertBST.n 130806 272646 (CertBST.n 130802 417483 CertBST.e CertBST.e) CertBST.e) (CertBST.n 130810 559053 CertBST.e CertBST.e)) (CertBST.n 130815 554664 (CertBST.n 130814 4202 CertBST.e CertBST.e) (CertBST.n 130922 264308 CertBST.e CertBST.e))) (CertBST.n 279766 412764 (CertBST.n 131033 561462 (CertBST.n 131027 521136 (CertBST.n 130966 285120 CertBST.e CertBST.e) CertBST.e) (CertBST.n 131070 572220 CertBST.e CertBST.e)) (CertBST.n 279942 240768 (CertBST.n 279882 264231 CertBST.e CertBST.e) (CertBST.n 280154 399135 CertBST.e CertBST.e)))) (CertBST.n 280738 276287 (CertBST.n 280533 561297 (CertBST.n 280414 407649 (CertBST.n 280377 420002 (CertBST.n 280241 551067 CertBST.e CertBST.e) CertBST.e) (CertBST.n 280495 561242 CertBST.e CertBST.e)) (CertBST.n 280571 269390 (CertBST.n 280549 547459 CertBST.e CertBST.e) (CertBST.n 280683 421542 CertBST.e CertBST.e))) (CertBST.n 280871 561649 (CertBST.n 280849 513359 (CertBST.n 280817 564839 (CertBST.n 280797 358721 CertBST.e CertBST.e) CertBST.e) (CertBST.n 280854 273834 CertBST.e CertBST.e)) (CertBST.n 281019 354387 (CertBST.n 280906 550638 CertBST.e CertBST.e) (CertBST.n 281133 359865 CertBST.e CertBST.e)))))))
private def certSub15 : CertBST := (CertBST.n 284918 267311 (CertBST.n 283058 215028 (CertBST.n 281946 537471 (CertBST.n 281509 424061 (CertBST.n 281405 271667 (CertBST.n 281307 206184 (CertBST.n 281287 389312 (CertBST.n 281253 566093 CertBST.e CertBST.e) CertBST.e) (CertBST.n 281330 391424 CertBST.e CertBST.e)) (CertBST.n 281481 356510 (CertBST.n 281458 367433 CertBST.e CertBST.e) (CertBST.n 281483 568359 CertBST.e CertBST.e))) (CertBST.n 281929 387123 (CertBST.n 281822 561660 (CertBST.n 281674 546249 (CertBST.n 281575 529716 CertBST.e CertBST.e) CertBST.e) (CertBST.n 281926 391512 CertBST.e CertBST.e)) (CertBST.n 281931 528693 (CertBST.n 281930 2024 CertBST.e CertBST.e) (CertBST.n 281934 533082 CertBST.e CertBST.e)))) (CertBST.n 282213 430892 (CertBST.n 282166 493724 (CertBST.n 281994 400290 (CertBST.n 281978 395901 (CertBST.n 281962 251064 CertBST.e CertBST.e) CertBST.e) (CertBST.n 282058 255453 CertBST.e CertBST.e)) (CertBST.n 282187 402644 (CertBST.n 282186 404679 CertBST.e CertBST.e) (CertBST.n 282202 254298 CertBST.e CertBST.e))) (CertBST.n 282470 264319 (CertBST.n 282442 259842 (CertBST.n 282422 368643 (CertBST.n 282349 408782 CertBST.e CertBST.e) CertBST.e) (CertBST.n 282445 240702 CertBST.e CertBST.e)) (CertBST.n 282902 411015 (CertBST.n 282523 386012 CertBST.e CertBST.e) (CertBST.n 283029 552992 CertBST.e CertBST.e))))) (CertBST.n 284014 564916 (CertBST.n 283755 419397 (CertBST.n 283531 277563 (CertBST.n 283275 428714 (CertBST.n 283226 403524 (CertBST.n 283127 265133 CertBST.e CertBST.e) CertBST.e) (CertBST.n 283389 371877 CertBST.e CertBST.e)) (CertBST.n 283594 406637 (CertBST.n 283542 264374 CertBST.e CertBST.e) (CertBST.n 283718 260777 CertBST.e CertBST.e))) (CertBST.n 283887 538736 (CertBST.n 283862 410586 (CertBST.n 283813 506825 (CertBST.n 283773 425579 CertBST.e CertBST.e) CertBST.e) (CertBST.n 283881 275957 CertBST.e CertBST.e)) (CertBST.n 283943 242165 (CertBST.n 283926 555852 CertBST.e CertBST.e) (CertBST.n 283989 546095 CertBST.e CertBST.e)))) (CertBST.n 284775 385605 (CertBST.n 284583 574640 (CertBST.n 284529 247643 (CertBST.n 284389 259776 (CertBST.n 284210 551133 CertBST.e CertBST.e) CertBST.e) (CertBST.n 284555 422400 CertBST.e CertBST.e)) (CertBST.n 284747 245157 (CertBST.n 284613 387002 CertBST.e CertBST.e) (CertBST.n 284763 389994 CertBST.e CertBST.e))) (CertBST.n 284795 534831 (CertBST.n 284779 3168 (CertBST.n 284778 286473 (CertBST.n 284777 428043 CertBST.e CertBST.e) CertBST.e) (CertBST.n 284783 530442 CertBST.e CertBST.e)) (CertBST.n 284843 394383 (CertBST.n 284811 418011 CertBST.e CertBST.e) (CertBST.n 284907 249546 CertBST.e CertBST.e)))))) (CertBST.n 285823 573221 (CertBST.n 285269 252054 (CertBST.n 285014 260667 (CertBST.n 284954 539748 (CertBST.n 284950 3014 (CertBST.n 284949 535359 (CertBST.n 284946 250074 CertBST.e CertBST.e) CertBST.e) (CertBST.n 284951 245685 CertBST.e CertBST.e)) (CertBST.n 284966 542685 (CertBST.n 284958 394911 CertBST.e CertBST.e) (CertBST.n 284982 397848 CertBST.e CertBST.e))) (CertBST.n 285142 547074 (CertBST.n 285067 273174 (CertBST.n 285037 224367 (CertBST.n 285035 421608 CertBST.e CertBST.e) CertBST.e) (CertBST.n 285078 402237 CertBST.e CertBST.e)) (CertBST.n 285206 551463 (CertBST.n 285150 264033 CertBST.e CertBST.e) (CertBST.n 285257 561671 CertBST.e CertBST.e)))) (CertBST.n 285577 255618 (CertBST.n 285462 406626 (CertBST.n 285318 572528 (CertBST.n 285293 572198 (CertBST.n 285291 420519 CertBST.e CertBST.e) CertBST.e) (CertBST.n 285323 559581 CertBST.e CertBST.e)) (CertBST.n 285547 419430 (CertBST.n 285515 413622 CertBST.e CertBST.e) (CertBST.n 285575 404844 CertBST.e CertBST.e))) (CertBST.n 285611 264396 (CertBST.n 285583 546414 (CertBST.n 285579 4048 (CertBST.n 285578 542025 CertBST.e CertBST.e) CertBST.e) (CertBST.n 285595 550803 CertBST.e CertBST.e)) (CertBST.n 285643 555192 (CertBST.n 285627 409233 CertBST.e CertBST.e) (CertBST.n 285803 421575 CertBST.e CertBST.e))))) (CertBST.n 287357 217140 (CertBST.n 286573 424358 (CertBST.n 286185 504669 (CertBST.n 286026 556842 (CertBST.n 285974 269445 (CertBST.n 285854 574926 CertBST.e CertBST.e) CertBST.e) (CertBST.n 286103 417956 CertBST.e CertBST.e)) (CertBST.n 286453 563849 (CertBST.n 286406 228063 CertBST.e CertBST.e) (CertBST.n 286513 556193 CertBST.e CertBST.e))) (CertBST.n 287127 561605 (CertBST.n 286718 281930 (CertBST.n 286603 563970 (CertBST.n 286581 546315 CertBST.e CertBST.e) CertBST.e) (CertBST.n 287087 252296 CertBST.e CertBST.e)) (CertBST.n 287293 358710 (CertBST.n 287229 363099 CertBST.e CertBST.e) (CertBST.n 287322 548361 CertBST.e CertBST.e)))) (CertBST.n 287485 2651 (CertBST.n 287469 499158 (CertBST.n 287453 212751 (CertBST.n 287437 354321 (CertBST.n 287421 503547 CertBST.e CertBST.e) CertBST.e) (CertBST.n 287462 393602 CertBST.e CertBST.e)) (CertBST.n 287477 208362 (CertBST.n 287473 349932 CertBST.e CertBST.e) (CertBST.n 287481 494769 CertBST.e CertBST.e))) (CertBST.n 287734 428417 (CertBST.n 287531 394251 (CertBST.n 287487 236742 (CertBST.n 287486 381579 CertBST.e CertBST.e) CertBST.e) (CertBST.n 287607 570306 CertBST.e CertBST.e)) (CertBST.n 287899 516780 (CertBST.n 287741 507936 CertBST.e CertBST.e) (CertBST.n 287942 556215 CertBST.e CertBST.e)))))))
private def certSub16 : CertBST := (CertBST.n 292842 265353 (CertBST.n 291119 548240 (CertBST.n 289429 534083 (CertBST.n 288530 271986 (CertBST.n 288374 424347 (CertBST.n 288302 236676 (CertBST.n 288297 570086 (CertBST.n 288181 502062 CertBST.e CertBST.e) CertBST.e) (CertBST.n 288303 384857 CertBST.e CertBST.e)) (CertBST.n 288487 376112 (CertBST.n 288457 563409 (CertBST.n 288411 286814 CertBST.e CertBST.e) CertBST.e) (CertBST.n 288509 512325 CertBST.e CertBST.e))) (CertBST.n 289046 560241 (CertBST.n 288875 419364 (CertBST.n 288623 561726 (CertBST.n 288587 219285 CertBST.e CertBST.e) CertBST.e) (CertBST.n 289009 271557 CertBST.e CertBST.e)) (CertBST.n 289189 416735 (CertBST.n 289078 410949 CertBST.e CertBST.e) (CertBST.n 289250 243309 CertBST.e CertBST.e)))) (CertBST.n 290386 533016 (CertBST.n 289943 547305 (CertBST.n 289658 250998 (CertBST.n 289631 369644 (CertBST.n 289533 225918 CertBST.e CertBST.e) CertBST.e) (CertBST.n 289675 426789 CertBST.e CertBST.e)) (CertBST.n 290122 267168 (CertBST.n 289981 565257 CertBST.e CertBST.e) (CertBST.n 290166 426734 CertBST.e CertBST.e))) (CertBST.n 290639 541970 (CertBST.n 290535 365211 (CertBST.n 290513 563673 (CertBST.n 290415 246642 CertBST.e CertBST.e) CertBST.e) (CertBST.n 290557 367488 CertBST.e CertBST.e)) (CertBST.n 290730 243276 (CertBST.n 290662 264341 CertBST.e CertBST.e) (CertBST.n 290731 559460 CertBST.e CertBST.e))))) (CertBST.n 291975 412423 (CertBST.n 291445 393591 (CertBST.n 291275 382899 (CertBST.n 291225 287364 (CertBST.n 291134 420101 (CertBST.n 291133 247236 CertBST.e CertBST.e) CertBST.e) (CertBST.n 291229 572660 CertBST.e CertBST.e)) (CertBST.n 291418 258687 (CertBST.n 291377 254210 CertBST.e CertBST.e) (CertBST.n 291421 529848 CertBST.e CertBST.e))) (CertBST.n 291782 424248 (CertBST.n 291681 206250 (CertBST.n 291581 516714 (CertBST.n 291477 219296 CertBST.e CertBST.e) CertBST.e) (CertBST.n 291729 408969 CertBST.e CertBST.e)) (CertBST.n 291926 410685 (CertBST.n 291837 406978 CertBST.e CertBST.e) (CertBST.n 291941 364133 CertBST.e CertBST.e)))) (CertBST.n 292070 412896 (CertBST.n 292054 3102 (CertBST.n 292050 240834 (CertBST.n 292038 411807 (CertBST.n 291990 411774 CertBST.e CertBST.e) CertBST.e) (CertBST.n 292053 286539 CertBST.e CertBST.e)) (CertBST.n 292058 530508 (CertBST.n 292055 428109 CertBST.e CertBST.e) (CertBST.n 292062 385671 CertBST.e CertBST.e))) (CertBST.n 292414 550748 (CertBST.n 292321 552486 (CertBST.n 292310 411741 (CertBST.n 292086 410718 CertBST.e CertBST.e) CertBST.e) (CertBST.n 292322 262812 CertBST.e CertBST.e)) (CertBST.n 292758 421124 (CertBST.n 292566 410652 CertBST.e CertBST.e) (CertBST.n 292822 412830 CertBST.e CertBST.e)))))) (CertBST.n 296221 574310 (CertBST.n 293858 367400 (CertBST.n 293151 286847 (CertBST.n 292999 268521 (CertBST.n 292997 413358 (CertBST.n 292971 420453 (CertBST.n 292943 278630 CertBST.e CertBST.e) CertBST.e) (CertBST.n 292998 554928 CertBST.e CertBST.e)) (CertBST.n 293078 412797 (CertBST.n 293073 530849 CertBST.e CertBST.e) (CertBST.n 293142 415404 CertBST.e CertBST.e))) (CertBST.n 293751 548603 (CertBST.n 293550 424127 (CertBST.n 293333 277145 (CertBST.n 293295 246851 CertBST.e CertBST.e) CertBST.e) (CertBST.n 293615 555093 CertBST.e CertBST.e)) (CertBST.n 293819 419738 (CertBST.n 293771 281952 CertBST.e CertBST.e) (CertBST.n 293829 529617 CertBST.e CertBST.e)))) (CertBST.n 294571 271920 (CertBST.n 294257 276419 (CertBST.n 294105 391380 (CertBST.n 294102 410619 (CertBST.n 294046 268334 CertBST.e CertBST.e) CertBST.e) (CertBST.n 294218 412005 CertBST.e CertBST.e)) (CertBST.n 294390 227700 (CertBST.n 294385 281743 CertBST.e CertBST.e) (CertBST.n 294450 352154 CertBST.e CertBST.e))) (CertBST.n 296113 552255 (CertBST.n 294909 380688 (CertBST.n 294881 420893 (CertBST.n 294586 256696 CertBST.e CertBST.e) CertBST.e) (CertBST.n 296070 552288 CertBST.e CertBST.e)) (CertBST.n 296150 267927 (CertBST.n 296127 247940 CertBST.e CertBST.e) (CertBST.n 296219 513480 CertBST.e CertBST.e))))) (CertBST.n 296609 285483 (CertBST.n 296358 253836 (CertBST.n 296327 534732 (CertBST.n 296325 389895 (CertBST.n 296313 569360 (CertBST.n 296262 403062 CertBST.e CertBST.e) CertBST.e) (CertBST.n 296326 1815 CertBST.e CertBST.e)) (CertBST.n 296334 249447 (CertBST.n 296330 394284 CertBST.e CertBST.e) (CertBST.n 296342 543510 CertBST.e CertBST.e))) (CertBST.n 296561 551199 (CertBST.n 296390 547899 (CertBST.n 296374 398673 (CertBST.n 296369 551166 CertBST.e CertBST.e) CertBST.e) (CertBST.n 296539 415756 CertBST.e CertBST.e)) (CertBST.n 296591 280335 (CertBST.n 296582 407451 CertBST.e CertBST.e) (CertBST.n 296593 430320 CertBST.e CertBST.e)))) (CertBST.n 296881 550077 (CertBST.n 296637 567501 (CertBST.n 296629 281094 (CertBST.n 296626 563112 (CertBST.n 296625 4158 CertBST.e CertBST.e) CertBST.e) (CertBST.n 296633 425931 CertBST.e CertBST.e)) (CertBST.n 296779 504570 (CertBST.n 296689 550110 CertBST.e CertBST.e) (CertBST.n 296838 262614 CertBST.e CertBST.e))) (CertBST.n 298550 413534 (CertBST.n 298374 241923 (CertBST.n 298314 416394 (CertBST.n 298109 573683 CertBST.e CertBST.e) CertBST.e) (CertBST.n 298471 570284 CertBST.e CertBST.e)) (CertBST.n 298673 552222 (CertBST.n 298558 535172 CertBST.e CertBST.e) (CertBST.n 298847 265221 CertBST.e CertBST.e)))))))
private def certSub17 : CertBST := (CertBST.n 303947 525393 (CertBST.n 301646 544203 (CertBST.n 300422 242979 (CertBST.n 299437 403733 (CertBST.n 298969 272943 (CertBST.n 298922 285714 (CertBST.n 298907 417901 (CertBST.n 298869 572550 CertBST.e CertBST.e) CertBST.e) (CertBST.n 298937 278564 CertBST.e CertBST.e)) (CertBST.n 299325 245091 (CertBST.n 299318 404459 CertBST.e CertBST.e) (CertBST.n 299417 569382 CertBST.e CertBST.e))) (CertBST.n 299950 269885 (CertBST.n 299821 413270 (CertBST.n 299625 258918 (CertBST.n 299597 238062 CertBST.e CertBST.e) CertBST.e) (CertBST.n 299893 426591 CertBST.e CertBST.e)) (CertBST.n 300246 269016 (CertBST.n 300113 424523 CertBST.e CertBST.e) (CertBST.n 300310 406967 CertBST.e CertBST.e)))) (CertBST.n 300961 265463 (CertBST.n 300759 506484 (CertBST.n 300757 220077 (CertBST.n 300721 550011 (CertBST.n 300646 407693 CertBST.e CertBST.e) CertBST.e) (CertBST.n 300758 364914 CertBST.e CertBST.e)) (CertBST.n 300917 281754 (CertBST.n 300875 214896 CertBST.e CertBST.e) (CertBST.n 300927 284922 CertBST.e CertBST.e))) (CertBST.n 301417 425480 (CertBST.n 301165 286352 (CertBST.n 301163 419331 (CertBST.n 301039 287309 CertBST.e CertBST.e) CertBST.e) (CertBST.n 301334 564630 CertBST.e CertBST.e)) (CertBST.n 301513 403326 (CertBST.n 301470 425711 CertBST.e CertBST.e) (CertBST.n 301638 412181 CertBST.e CertBST.e))))) (CertBST.n 302933 572649 (CertBST.n 302197 422202 (CertBST.n 301941 568161 (CertBST.n 301801 547514 (CertBST.n 301787 421289 (CertBST.n 301759 390599 CertBST.e CertBST.e) CertBST.e) (CertBST.n 301919 502436 CertBST.e CertBST.e)) (CertBST.n 301963 431178 (CertBST.n 301946 246609 CertBST.e CertBST.e) (CertBST.n 302025 415811 CertBST.e CertBST.e))) (CertBST.n 302709 563772 (CertBST.n 302446 507947 (CertBST.n 302410 384780 (CertBST.n 302269 565290 CertBST.e CertBST.e) CertBST.e) (CertBST.n 302453 277365 CertBST.e CertBST.e)) (CertBST.n 302901 559383 (CertBST.n 302827 409189 CertBST.e CertBST.e) (CertBST.n 302917 286242 CertBST.e CertBST.e)))) (CertBST.n 303001 400466 (CertBST.n 302966 277464 (CertBST.n 302961 426690 (CertBST.n 302949 431079 (CertBST.n 302938 278597 CertBST.e CertBST.e) CertBST.e) (CertBST.n 302965 4147 CertBST.e CertBST.e)) (CertBST.n 302969 281853 (CertBST.n 302967 563871 CertBST.e CertBST.e) (CertBST.n 302973 568260 CertBST.e CertBST.e))) (CertBST.n 303421 246180 (CertBST.n 303093 272976 (CertBST.n 303029 417813 (CertBST.n 303018 430551 CertBST.e CertBST.e) CertBST.e) (CertBST.n 303102 563948 CertBST.e CertBST.e)) (CertBST.n 303563 224862 (CertBST.n 303513 424545 CertBST.e CertBST.e) (CertBST.n 303869 376266 CertBST.e CertBST.e)))))) (CertBST.n 305786 574332 (CertBST.n 304971 1628 (CertBST.n 304529 256652 (CertBST.n 304317 563145 (CertBST.n 304042 426162 (CertBST.n 304031 260744 (CertBST.n 303994 528627 CertBST.e CertBST.e) CertBST.e) (CertBST.n 304203 376167 CertBST.e CertBST.e)) (CertBST.n 304459 234597 (CertBST.n 304342 266838 CertBST.e CertBST.e) (CertBST.n 304518 241890 CertBST.e CertBST.e))) (CertBST.n 304966 569426 (CertBST.n 304817 552189 (CertBST.n 304715 521004 (CertBST.n 304599 411334 CertBST.e CertBST.e) CertBST.e) (CertBST.n 304935 574728 CertBST.e CertBST.e)) (CertBST.n 304969 236841 (CertBST.n 304967 363000 CertBST.e CertBST.e) (CertBST.n 304970 526515 CertBST.e CertBST.e)))) (CertBST.n 305274 429495 (CertBST.n 305019 367389 (CertBST.n 305003 225819 (CertBST.n 304987 512226 (CertBST.n 304975 507837 CertBST.e CertBST.e) CertBST.e) (CertBST.n 305018 242220 CertBST.e CertBST.e)) (CertBST.n 305066 281325 (CertBST.n 305035 371778 CertBST.e CertBST.e) (CertBST.n 305099 230208 CertBST.e CertBST.e))) (CertBST.n 305549 556292 (CertBST.n 305401 265386 (CertBST.n 305370 420046 (CertBST.n 305341 564234 CertBST.e CertBST.e) CertBST.e) (CertBST.n 305530 284658 CertBST.e CertBST.e)) (CertBST.n 305641 409145 (CertBST.n 305578 221474 CertBST.e CertBST.e) (CertBST.n 305691 372845 CertBST.e CertBST.e))))) (CertBST.n 306333 533742 (CertBST.n 306043 554961 (CertBST.n 306026 565554 (CertBST.n 305995 380556 (CertBST.n 305994 420717 (CertBST.n 305978 569943 CertBST.e CertBST.e) CertBST.e) (CertBST.n 306010 275880 CertBST.e CertBST.e)) (CertBST.n 306041 413391 (CertBST.n 306038 417780 CertBST.e CertBST.e) (CertBST.n 306042 2090 CertBST.e CertBST.e))) (CertBST.n 306170 280269 (CertBST.n 306106 425106 (CertBST.n 306090 567732 (CertBST.n 306046 559350 CertBST.e CertBST.e) CertBST.e) (CertBST.n 306145 573342 CertBST.e CertBST.e)) (CertBST.n 306301 251724 (CertBST.n 306174 528528 CertBST.e CertBST.e) (CertBST.n 306317 247335 CertBST.e CertBST.e)))) (CertBST.n 306429 393294 (CertBST.n 306361 384516 (CertBST.n 306353 242946 (CertBST.n 306349 388905 (CertBST.n 306346 419958 CertBST.e CertBST.e) CertBST.e) (CertBST.n 306357 529353 CertBST.e CertBST.e)) (CertBST.n 306366 430221 (CertBST.n 306365 4257 CertBST.e CertBST.e) (CertBST.n 306367 285384 CertBST.e CertBST.e))) (CertBST.n 306621 564267 (CertBST.n 306609 351021 (CertBST.n 306602 278388 (CertBST.n 306559 559427 CertBST.e CertBST.e) CertBST.e) (CertBST.n 306619 424215 CertBST.e CertBST.e)) (CertBST.n 306653 559130 (CertBST.n 306637 533247 CertBST.e CertBST.e) (CertBST.n 306709 254177 CertBST.e CertBST.e)))))))
private def certSub18 : CertBST := (CertBST.n 308950 269082 (CertBST.n 307611 543048 (CertBST.n 307118 551628 (CertBST.n 307061 430980 (CertBST.n 306986 273999 (CertBST.n 306870 225456 (CertBST.n 306858 564795 (CertBST.n 306733 565972 CertBST.e CertBST.e) CertBST.e) (CertBST.n 306877 563178 CertBST.e CertBST.e)) (CertBST.n 307030 400433 (CertBST.n 307019 238986 CertBST.e CertBST.e) (CertBST.n 307050 415569 CertBST.e CertBST.e))) (CertBST.n 307110 406791 (CertBST.n 307098 411180 (CertBST.n 307082 269610 (CertBST.n 307066 387057 CertBST.e CertBST.e) CertBST.e) (CertBST.n 307102 280412 CertBST.e CertBST.e)) (CertBST.n 307114 4301 (CertBST.n 307113 402402 CertBST.e CertBST.e) (CertBST.n 307115 547239 CertBST.e CertBST.e)))) (CertBST.n 307518 547866 (CertBST.n 307501 266970 (CertBST.n 307157 546084 (CertBST.n 307133 565356 (CertBST.n 307130 556017 CertBST.e CertBST.e) CertBST.e) (CertBST.n 307178 560406 CertBST.e CertBST.e)) (CertBST.n 307513 262581 (CertBST.n 307509 407418 CertBST.e CertBST.e) (CertBST.n 307517 1848 CertBST.e CertBST.e))) (CertBST.n 307601 547437 (CertBST.n 307581 246279 (CertBST.n 307545 269808 (CertBST.n 307519 403029 CertBST.e CertBST.e) CertBST.e) (CertBST.n 307593 406989 CertBST.e CertBST.e)) (CertBST.n 307609 3025 (CertBST.n 307605 261030 CertBST.e CertBST.e) (CertBST.n 307610 256641 CertBST.e CertBST.e))))) (CertBST.n 308437 284361 (CertBST.n 307879 417868 (CertBST.n 307673 411378 (CertBST.n 307641 551826 (CertBST.n 307625 265419 (CertBST.n 307613 402600 CertBST.e CertBST.e) CertBST.e) (CertBST.n 307645 245190 CertBST.e CertBST.e)) (CertBST.n 307865 274197 (CertBST.n 307709 247368 CertBST.e CertBST.e) (CertBST.n 307877 413204 CertBST.e CertBST.e))) (CertBST.n 308113 550539 (CertBST.n 308065 495924 (CertBST.n 308054 517638 (CertBST.n 307913 272987 CertBST.e CertBST.e) CertBST.e) (CertBST.n 308106 428637 CertBST.e CertBST.e)) (CertBST.n 308310 269115 (CertBST.n 308121 560604 CertBST.e CertBST.e) (CertBST.n 308374 266937 CertBST.e CertBST.e)))) (CertBST.n 308614 240801 (CertBST.n 308454 268059 (CertBST.n 308442 528330 (CertBST.n 308439 429198 (CertBST.n 308438 2013 CertBST.e CertBST.e) CertBST.e) (CertBST.n 308446 386760 CertBST.e CertBST.e)) (CertBST.n 308470 269148 (CertBST.n 308459 424094 CertBST.e CertBST.e) (CertBST.n 308541 246213 CertBST.e CertBST.e))) (CertBST.n 308761 413237 (CertBST.n 308702 402611 (CertBST.n 308694 266904 (CertBST.n 308633 420156 CertBST.e CertBST.e) CertBST.e) (CertBST.n 308709 574805 CertBST.e CertBST.e)) (CertBST.n 308846 406659 (CertBST.n 308837 404756 CertBST.e CertBST.e) (CertBST.n 308913 551100 CertBST.e CertBST.e)))))) (CertBST.n 313423 236973 (CertBST.n 310486 269049 (CertBST.n 309678 542795 (CertBST.n 309406 267344 (CertBST.n 309206 267993 (CertBST.n 309131 259919 (CertBST.n 309067 359733 CertBST.e CertBST.e) CertBST.e) (CertBST.n 309243 285131 CertBST.e CertBST.e)) (CertBST.n 309565 245124 (CertBST.n 309462 267960 CertBST.e CertBST.e) (CertBST.n 309657 564993 CertBST.e CertBST.e))) (CertBST.n 309990 567996 (CertBST.n 309946 261107 (CertBST.n 309917 251207 (CertBST.n 309739 281402 CertBST.e CertBST.e) CertBST.e) (CertBST.n 309978 360492 CertBST.e CertBST.e)) (CertBST.n 310441 420761 (CertBST.n 310138 391446 CertBST.e CertBST.e) (CertBST.n 310461 564201 CertBST.e CertBST.e)))) (CertBST.n 310905 268763 (CertBST.n 310665 269577 (CertBST.n 310623 429011 (CertBST.n 310589 247302 (CertBST.n 310561 549978 CertBST.e CertBST.e) CertBST.e) (CertBST.n 310631 530750 CertBST.e CertBST.e)) (CertBST.n 310774 229878 (CertBST.n 310681 278586 CertBST.e CertBST.e) (CertBST.n 310878 268697 CertBST.e CertBST.e))) (CertBST.n 311247 425513 (CertBST.n 311157 286143 (CertBST.n 311146 264275 (CertBST.n 311063 554774 CertBST.e CertBST.e) CertBST.e) (CertBST.n 311210 572121 CertBST.e CertBST.e)) (CertBST.n 311293 525525 (CertBST.n 311257 256421 CertBST.e CertBST.e) (CertBST.n 313421 557326 CertBST.e CertBST.e))))) (CertBST.n 314329 425612 (CertBST.n 313903 522258 (CertBST.n 313895 264132 (CertBST.n 313885 238854 (CertBST.n 313685 247742 (CertBST.n 313645 491535 CertBST.e CertBST.e) CertBST.e) (CertBST.n 313893 526647 CertBST.e CertBST.e)) (CertBST.n 313901 1496 (CertBST.n 313897 381810 CertBST.e CertBST.e) (CertBST.n 313902 232584 CertBST.e CertBST.e))) (CertBST.n 314059 241791 (CertBST.n 313965 197472 (CertBST.n 313959 542003 (CertBST.n 313917 380424 CertBST.e CertBST.e) CertBST.e) (CertBST.n 314029 342309 CertBST.e CertBST.e)) (CertBST.n 314157 201861 (CertBST.n 314093 487146 CertBST.e CertBST.e) (CertBST.n 314309 425172 CertBST.e CertBST.e)))) (CertBST.n 316379 395714 (CertBST.n 316015 285857 (CertBST.n 315819 227964 (CertBST.n 315806 287177 (CertBST.n 314343 384879 CertBST.e CertBST.e) CertBST.e) (CertBST.n 315926 249414 CertBST.e CertBST.e)) (CertBST.n 316285 552563 (CertBST.n 316142 425469 CertBST.e CertBST.e) (CertBST.n 316343 214973 CertBST.e CertBST.e))) (CertBST.n 316591 574398 (CertBST.n 316583 284724 (CertBST.n 316566 407385 (CertBST.n 316502 406296 CertBST.e CertBST.e) CertBST.e) (CertBST.n 316587 429561 CertBST.e CertBST.e)) (CertBST.n 316630 3069 (CertBST.n 316629 286572 CertBST.e CertBST.e) (CertBST.n 316631 428142 CertBST.e CertBST.e)))))))
private def certSub19 : CertBST := (CertBST.n 321494 263604 (CertBST.n 319127 525294 (CertBST.n 317654 408408 (CertBST.n 317005 243353 (CertBST.n 316886 407352 (CertBST.n 316662 406329 (CertBST.n 316646 408507 (CertBST.n 316638 406362 CertBST.e CertBST.e) CertBST.e) (CertBST.n 316727 255519 CertBST.e CertBST.e)) (CertBST.n 316986 558723 (CertBST.n 316982 417153 CertBST.e CertBST.e) (CertBST.n 316990 272316 CertBST.e CertBST.e))) (CertBST.n 317373 426536 (CertBST.n 317174 224741 (CertBST.n 317142 406263 (CertBST.n 317082 424160 CertBST.e CertBST.e) CertBST.e) (CertBST.n 317339 429572 CertBST.e CertBST.e)) (CertBST.n 317530 258929 (CertBST.n 317398 408441 CertBST.e CertBST.e) (CertBST.n 317547 420420 CertBST.e CertBST.e)))) (CertBST.n 318127 430991 (CertBST.n 317813 283052 (CertBST.n 317739 552893 (CertBST.n 317718 419793 (CertBST.n 317693 544071 CertBST.e CertBST.e) CertBST.e) (CertBST.n 317759 418022 CertBST.e CertBST.e)) (CertBST.n 318039 274186 (CertBST.n 317997 210639 CertBST.e CertBST.e) (CertBST.n 318053 247709 CertBST.e CertBST.e))) (CertBST.n 318665 416801 (CertBST.n 318347 286341 (CertBST.n 318326 541739 (CertBST.n 318251 247610 CertBST.e CertBST.e) CertBST.e) (CertBST.n 318587 351065 CertBST.e CertBST.e)) (CertBST.n 318699 387189 (CertBST.n 318678 406230 CertBST.e CertBST.e) (CertBST.n 318901 254507 CertBST.e CertBST.e))))) (CertBST.n 320742 263670 (CertBST.n 320390 524469 (CertBST.n 319882 365310 (CertBST.n 319349 259908 (CertBST.n 319343 215655 (CertBST.n 319175 528671 CertBST.e CertBST.e) CertBST.e) (CertBST.n 319846 387222 CertBST.e CertBST.e)) (CertBST.n 320237 567798 (CertBST.n 319978 428901 CertBST.e CertBST.e) (CertBST.n 320253 234696 CertBST.e CertBST.e))) (CertBST.n 320726 1980 (CertBST.n 320662 262548 (CertBST.n 320598 264726 (CertBST.n 320395 537284 CertBST.e CertBST.e) CertBST.e) (CertBST.n 320725 284394 CertBST.e CertBST.e)) (CertBST.n 320730 263703 (CertBST.n 320727 429231 CertBST.e CertBST.e) (CertBST.n 320734 264792 CertBST.e CertBST.e)))) (CertBST.n 321130 556259 (CertBST.n 321017 543939 (CertBST.n 320922 413523 (CertBST.n 320842 282942 (CertBST.n 320758 264759 CertBST.e CertBST.e) CertBST.e) (CertBST.n 320982 262515 CertBST.e CertBST.e)) (CertBST.n 321019 399102 (CertBST.n 321018 254265 CertBST.e CertBST.e) (CertBST.n 321085 276298 CertBST.e CertBST.e))) (CertBST.n 321309 276474 (CertBST.n 321247 538505 (CertBST.n 321238 264693 (CertBST.n 321167 243210 CertBST.e CertBST.e) CertBST.e) (CertBST.n 321271 420750 CertBST.e CertBST.e)) (CertBST.n 321375 541706 (CertBST.n 321355 364122 CertBST.e CertBST.e) (CertBST.n 321453 550352 CertBST.e CertBST.e)))))) (CertBST.n 324698 395373 (CertBST.n 323465 545952 (CertBST.n 322749 564168 (CertBST.n 322262 556985 (CertBST.n 322093 355476 (CertBST.n 321817 538527 (CertBST.n 321750 263571 CertBST.e CertBST.e) CertBST.e) (CertBST.n 322127 241175 CertBST.e CertBST.e)) (CertBST.n 322394 278168 (CertBST.n 322342 548504 CertBST.e CertBST.e) (CertBST.n 322426 395835 CertBST.e CertBST.e))) (CertBST.n 323005 402281 (CertBST.n 322903 417890 (CertBST.n 322847 259710 (CertBST.n 322774 264660 CertBST.e CertBST.e) CertBST.e) (CertBST.n 322919 563816 CertBST.e CertBST.e)) (CertBST.n 323246 557040 (CertBST.n 323199 373956 CertBST.e CertBST.e) (CertBST.n 323255 551804 CertBST.e CertBST.e)))) (CertBST.n 324453 228195 (CertBST.n 323993 428934 (CertBST.n 323901 246147 (CertBST.n 323517 430001 (CertBST.n 323498 384846 CertBST.e CertBST.e) CertBST.e) (CertBST.n 323933 430925 CertBST.e CertBST.e)) (CertBST.n 324310 260304 (CertBST.n 324054 258126 CertBST.e CertBST.e) (CertBST.n 324394 548537 CertBST.e CertBST.e))) (CertBST.n 324566 259215 (CertBST.n 324506 500291 (CertBST.n 324461 517869 (CertBST.n 324457 373032 CertBST.e CertBST.e) CertBST.e) (CertBST.n 324551 519860 CertBST.e CertBST.e)) (CertBST.n 324694 2970 (CertBST.n 324693 395406 CertBST.e CertBST.e) (CertBST.n 324695 394317 CertBST.e CertBST.e))))) (CertBST.n 324829 386628 (CertBST.n 324774 250503 (CertBST.n 324758 1881 (CertBST.n 324726 393162 (CertBST.n 324710 395340 (CertBST.n 324702 393195 CertBST.e CertBST.e) CertBST.e) (CertBST.n 324757 250569 CertBST.e CertBST.e)) (CertBST.n 324762 250536 (CertBST.n 324759 249480 CertBST.e CertBST.e) (CertBST.n 324766 251625 CertBST.e CertBST.e))) (CertBST.n 324823 3234 (CertBST.n 324821 2145 (CertBST.n 324790 251592 (CertBST.n 324778 498113 CertBST.e CertBST.e) CertBST.e) (CertBST.n 324822 22 CertBST.e CertBST.e)) (CertBST.n 324826 3993 (CertBST.n 324825 528198 CertBST.e CertBST.e) (CertBST.n 324827 530376 CertBST.e CertBST.e)))) (CertBST.n 324854 2937 (CertBST.n 324839 534765 (CertBST.n 324837 532587 (CertBST.n 324831 385539 (CertBST.n 324830 2904 CertBST.e CertBST.e) CertBST.e) (CertBST.n 324838 4026 CertBST.e CertBST.e)) (CertBST.n 324846 533643 (CertBST.n 324842 532554 CertBST.e CertBST.e) (CertBST.n 324853 391017 CertBST.e CertBST.e))) (CertBST.n 324950 255948 (CertBST.n 324862 388806 (CertBST.n 324858 390984 (CertBST.n 324855 389928 CertBST.e CertBST.e) CertBST.e) (CertBST.n 324886 254859 CertBST.e CertBST.e)) (CertBST.n 325022 574409 (CertBST.n 325014 253770 CertBST.e CertBST.e) (CertBST.n 325062 253803 CertBST.e CertBST.e)))))))
private def certSub20 : CertBST := (CertBST.n 333101 411290 (CertBST.n 325782 547833 (CertBST.n 325338 399762 (CertBST.n 325142 399696 (CertBST.n 325094 254892 (CertBST.n 325082 254925 (CertBST.n 325079 253869 (CertBST.n 325078 1914 CertBST.e CertBST.e) CertBST.e) (CertBST.n 325086 256014 CertBST.e CertBST.e)) (CertBST.n 325115 494813 (CertBST.n 325110 255981 CertBST.e CertBST.e) (CertBST.n 325119 538461 CertBST.e CertBST.e))) (CertBST.n 325318 398640 (CertBST.n 325247 573716 (CertBST.n 325206 397518 (CertBST.n 325190 246840 CertBST.e CertBST.e) CertBST.e) (CertBST.n 325270 398607 CertBST.e CertBST.e)) (CertBST.n 325334 3003 (CertBST.n 325333 399795 CertBST.e CertBST.e) (CertBST.n 325335 398706 CertBST.e CertBST.e)))) (CertBST.n 325589 541365 (CertBST.n 325437 573408 (CertBST.n 325366 397551 (CertBST.n 325350 399729 (CertBST.n 325342 397584 CertBST.e CertBST.e) CertBST.e) (CertBST.n 325398 541266 CertBST.e CertBST.e)) (CertBST.n 325526 543444 (CertBST.n 325462 542355 CertBST.e CertBST.e) (CertBST.n 325574 543477 CertBST.e CertBST.e))) (CertBST.n 325598 542421 (CertBST.n 325594 541332 (CertBST.n 325591 543543 (CertBST.n 325590 4092 CertBST.e CertBST.e) CertBST.e) (CertBST.n 325595 223278 CertBST.e CertBST.e)) (CertBST.n 325622 542388 (CertBST.n 325606 541299 CertBST.e CertBST.e) (CertBST.n 325718 546744 CertBST.e CertBST.e))))) (CertBST.n 326806 402996 (CertBST.n 326029 517737 (CertBST.n 325854 546810 (CertBST.n 325847 547932 (CertBST.n 325846 4125 (CertBST.n 325845 545754 CertBST.e CertBST.e) CertBST.e) (CertBST.n 325850 545721 CertBST.e CertBST.e)) (CertBST.n 325878 546777 (CertBST.n 325862 545688 CertBST.e CertBST.e) (CertBST.n 326026 566159 CertBST.e CertBST.e))) (CertBST.n 326533 280280 (CertBST.n 326201 557216 (CertBST.n 326189 500313 (CertBST.n 326102 547800 CertBST.e CertBST.e) CertBST.e) (CertBST.n 326358 546711 CertBST.e CertBST.e)) (CertBST.n 326614 545622 (CertBST.n 326590 413545 CertBST.e CertBST.e) (CertBST.n 326742 401907 CertBST.e CertBST.e)))) (CertBST.n 327126 402963 (CertBST.n 326878 401973 (CertBST.n 326871 403095 (CertBST.n 326870 3036 (CertBST.n 326869 404184 CertBST.e CertBST.e) CertBST.e) (CertBST.n 326874 404151 CertBST.e CertBST.e)) (CertBST.n 326902 401940 (CertBST.n 326886 404118 CertBST.e CertBST.e) (CertBST.n 327071 546183 CertBST.e CertBST.e))) (CertBST.n 327638 404052 (CertBST.n 327445 394999 (CertBST.n 327382 401874 (CertBST.n 327158 228789 CertBST.e CertBST.e) CertBST.e) (CertBST.n 327607 400136 CertBST.e CertBST.e)) (CertBST.n 327677 239118 (CertBST.n 327669 394724 CertBST.e CertBST.e) (CertBST.n 332989 269511 CertBST.e CertBST.e)))))) (CertBST.n 337755 424314 (CertBST.n 334777 369600 (CertBST.n 334187 267586 (CertBST.n 333527 508695 (CertBST.n 333525 219021 (CertBST.n 333481 417857 (CertBST.n 333447 519816 CertBST.e CertBST.e) CertBST.e) (CertBST.n 333526 363858 CertBST.e CertBST.e)) (CertBST.n 333669 258720 (CertBST.n 333627 284669 CertBST.e CertBST.e) (CertBST.n 333706 564509 CertBST.e CertBST.e))) (CertBST.n 334421 210617 (CertBST.n 334265 371756 (CertBST.n 334237 287166 (CertBST.n 334199 430100 CertBST.e CertBST.e) CertBST.e) (CertBST.n 334281 543774 CertBST.e CertBST.e)) (CertBST.n 334633 219417 (CertBST.n 334629 509091 CertBST.e CertBST.e) (CertBST.n 334637 364254 CertBST.e CertBST.e)))) (CertBST.n 335687 241362 (CertBST.n 335414 267652 (CertBST.n 335103 407066 (CertBST.n 335031 277420 (CertBST.n 334843 556127 CertBST.e CertBST.e) CertBST.e) (CertBST.n 335174 573650 CertBST.e CertBST.e)) (CertBST.n 335530 570053 (CertBST.n 335511 376068 CertBST.e CertBST.e) (CertBST.n 335643 425216 CertBST.e CertBST.e))) (CertBST.n 337367 272712 (CertBST.n 337306 430958 (CertBST.n 335741 521763 (CertBST.n 335717 241208 CertBST.e CertBST.e) CertBST.e) (CertBST.n 337333 502095 CertBST.e CertBST.e)) (CertBST.n 337717 507914 (CertBST.n 337434 420783 CertBST.e CertBST.e) (CertBST.n 337735 287067 CertBST.e CertBST.e))))) (CertBST.n 339342 280775 (CertBST.n 338458 565620 (CertBST.n 338230 406560 (CertBST.n 337903 539594 (CertBST.n 337769 555115 (CertBST.n 337765 403557 CertBST.e CertBST.e) CertBST.e) (CertBST.n 338175 267245 CertBST.e CertBST.e)) (CertBST.n 338358 533258 (CertBST.n 338315 264044 CertBST.e CertBST.e) (CertBST.n 338377 547404 CertBST.e CertBST.e))) (CertBST.n 338942 430848 (CertBST.n 338873 416493 (CertBST.n 338759 573474 (CertBST.n 338543 398266 CertBST.e CertBST.e) CertBST.e) (CertBST.n 338889 382866 CertBST.e CertBST.e)) (CertBST.n 339189 347754 (CertBST.n 339034 399080 CertBST.e CertBST.e) (CertBST.n 339271 282678 CertBST.e CertBST.e)))) (CertBST.n 339787 411081 (CertBST.n 339655 512270 (CertBST.n 339527 569085 (CertBST.n 339482 275946 (CertBST.n 339353 415646 CertBST.e CertBST.e) CertBST.e) (CertBST.n 339630 416471 CertBST.e CertBST.e)) (CertBST.n 339782 551529 (CertBST.n 339781 265122 CertBST.e CertBST.e) (CertBST.n 339783 2948 CertBST.e CertBST.e))) (CertBST.n 339847 419859 (CertBST.n 339831 415470 (CertBST.n 339815 273900 (CertBST.n 339799 560307 CertBST.e CertBST.e) CertBST.e) (CertBST.n 339837 520674 CertBST.e CertBST.e)) (CertBST.n 339911 278289 (CertBST.n 339853 548306 CertBST.e CertBST.e) (CertBST.n 341082 352143 CertBST.e CertBST.e)))))))
private def certSub21 : CertBST := (CertBST.n 350665 254100 (CertBST.n 345911 424457 (CertBST.n 343518 420882 (CertBST.n 341861 548394 (CertBST.n 341541 555896 (CertBST.n 341471 568205 (CertBST.n 341206 272283 (CertBST.n 341157 411356 CertBST.e CertBST.e) CertBST.e) (CertBST.n 341533 551540 CertBST.e CertBST.e)) (CertBST.n 341627 276386 (CertBST.n 341614 547107 CertBST.e CertBST.e) (CertBST.n 341818 391578 CertBST.e CertBST.e))) (CertBST.n 342574 281732 (CertBST.n 342445 430518 (CertBST.n 342398 394713 (CertBST.n 342181 282557 CertBST.e CertBST.e) CertBST.e) (CertBST.n 342569 569954 CertBST.e CertBST.e)) (CertBST.n 343349 573936 (CertBST.n 342633 277101 CertBST.e CertBST.e) (CertBST.n 343438 277387 CertBST.e CertBST.e)))) (CertBST.n 345525 504306 (CertBST.n 343879 386199 (CertBST.n 343614 273185 (CertBST.n 343546 242264 (CertBST.n 343542 227667 CertBST.e CertBST.e) CertBST.e) (CertBST.n 343845 265034 CertBST.e CertBST.e)) (CertBST.n 344046 256718 (CertBST.n 343933 519585 CertBST.e CertBST.e) (CertBST.n 344061 232320 CertBST.e CertBST.e))) (CertBST.n 345785 423786 (CertBST.n 345595 246653 (CertBST.n 345579 546326 (CertBST.n 345549 542036 CertBST.e CertBST.e) CertBST.e) (CertBST.n 345781 282216 CertBST.e CertBST.e)) (CertBST.n 345837 426492 (CertBST.n 345789 568623 CertBST.e CertBST.e) (CertBST.n 345838 515559 CertBST.e CertBST.e))))) (CertBST.n 349022 565037 (CertBST.n 347433 559493 (CertBST.n 346555 499224 (CertBST.n 346070 411092 (CertBST.n 346069 271623 (CertBST.n 345957 263109 CertBST.e CertBST.e) CertBST.e) (CertBST.n 346422 548460 CertBST.e CertBST.e)) (CertBST.n 346870 393668 (CertBST.n 346847 556171 CertBST.e CertBST.e) (CertBST.n 346875 574772 CertBST.e CertBST.e))) (CertBST.n 347886 263978 (CertBST.n 347582 561308 (CertBST.n 347563 252329 (CertBST.n 347447 409211 CertBST.e CertBST.e) CertBST.e) (CertBST.n 347598 251130 CertBST.e CertBST.e)) (CertBST.n 348666 233453 (CertBST.n 348029 521730 CertBST.e CertBST.e) (CertBST.n 349006 269456 CertBST.e CertBST.e)))) (CertBST.n 349951 426767 (CertBST.n 349630 241109 (CertBST.n 349575 521994 (CertBST.n 349574 377157 (CertBST.n 349146 546425 CertBST.e CertBST.e) CertBST.e) (CertBST.n 349621 503217 CertBST.e CertBST.e)) (CertBST.n 349910 362769 (CertBST.n 349909 221199 CertBST.e CertBST.e) (CertBST.n 349911 507606 CertBST.e CertBST.e))) (CertBST.n 350361 424479 (CertBST.n 350315 421476 (CertBST.n 350205 403403 (CertBST.n 350134 419771 CertBST.e CertBST.e) CertBST.e) (CertBST.n 350333 396077 CertBST.e CertBST.e)) (CertBST.n 350518 258786 (CertBST.n 350486 282612 CertBST.e CertBST.e) (CertBST.n 350638 398981 CertBST.e CertBST.e)))))) (CertBST.n 353622 417560 (CertBST.n 352101 556919 (CertBST.n 351191 261085 (CertBST.n 350901 400070 (CertBST.n 350878 258852 (CertBST.n 350686 408870 (CertBST.n 350682 421256 CertBST.e CertBST.e) CertBST.e) (CertBST.n 350887 519882 CertBST.e CertBST.e)) (CertBST.n 351031 428813 (CertBST.n 350905 574673 CertBST.e CertBST.e) (CertBST.n 351115 286044 CertBST.e CertBST.e))) (CertBST.n 351803 416867 (CertBST.n 351390 430089 (CertBST.n 351322 422070 (CertBST.n 351214 273097 CertBST.e CertBST.e) CertBST.e) (CertBST.n 351659 360866 CertBST.e CertBST.e)) (CertBST.n 351903 411444 (CertBST.n 351895 234498 CertBST.e CertBST.e) (CertBST.n 351947 419804 CertBST.e CertBST.e)))) (CertBST.n 353131 415074 (CertBST.n 352715 506880 (CertBST.n 352670 282590 (CertBST.n 352606 415745 (CertBST.n 352153 422312 CertBST.e CertBST.e) CertBST.e) (CertBST.n 352693 502161 CertBST.e CertBST.e)) (CertBST.n 352869 278520 (CertBST.n 352746 569349 CertBST.e CertBST.e) (CertBST.n 353021 525492 CertBST.e CertBST.e))) (CertBST.n 353510 274109 (CertBST.n 353431 543873 (CertBST.n 353259 273504 (CertBST.n 353195 559911 CertBST.e CertBST.e) CertBST.e) (CertBST.n 353461 502194 CertBST.e CertBST.e)) (CertBST.n 353590 254397 (CertBST.n 353589 382404 CertBST.e CertBST.e) (CertBST.n 353591 278102 CertBST.e CertBST.e))))) (CertBST.n 354582 530904 (CertBST.n 353725 373626 (CertBST.n 353717 3795 (CertBST.n 353685 378015 (CertBST.n 353670 243386 (CertBST.n 353653 523974 CertBST.e CertBST.e) CertBST.e) (CertBST.n 353701 233178 CertBST.e CertBST.e)) (CertBST.n 353719 369237 (CertBST.n 353718 510807 CertBST.e CertBST.e) (CertBST.n 353721 515196 CertBST.e CertBST.e))) (CertBST.n 354091 394350 (CertBST.n 353973 503283 (CertBST.n 353838 526350 (CertBST.n 353781 237567 CertBST.e CertBST.e) CertBST.e) (CertBST.n 354089 535139 CertBST.e CertBST.e)) (CertBST.n 354159 272052 (CertBST.n 354133 544214 CertBST.e CertBST.e) (CertBST.n 354229 504372 CertBST.e CertBST.e)))) (CertBST.n 354741 503250 (CertBST.n 354618 428505 (CertBST.n 354614 3080 (CertBST.n 354613 424116 (CertBST.n 354598 386067 CertBST.e CertBST.e) CertBST.e) (CertBST.n 354615 568953 CertBST.e CertBST.e)) (CertBST.n 354667 258830 (CertBST.n 354622 286935 CertBST.e CertBST.e) (CertBST.n 354678 390456 CertBST.e CertBST.e))) (CertBST.n 354937 408078 (CertBST.n 354841 548130 (CertBST.n 354806 245619 (CertBST.n 354742 535293 CertBST.e CertBST.e) CertBST.e) (CertBST.n 354870 250008 CertBST.e CertBST.e)) (CertBST.n 354939 263241 (CertBST.n 354938 552915 CertBST.e CertBST.e) (CertBST.n 354973 237864 CertBST.e CertBST.e)))))))
private def certSub22 : CertBST := (CertBST.n 362167 282084 (CertBST.n 358634 403700 (CertBST.n 356333 258632 (CertBST.n 355765 504339 (CertBST.n 355326 572418 (CertBST.n 355115 393261 (CertBST.n 355094 403766 (CertBST.n 354975 524271 CertBST.e CertBST.e) CertBST.e) (CertBST.n 355126 539682 CertBST.e CertBST.e)) (CertBST.n 355557 269522 (CertBST.n 355479 260898 CertBST.e CertBST.e) (CertBST.n 355638 399234 CertBST.e CertBST.e))) (CertBST.n 355934 550572 (CertBST.n 355926 264165 (CertBST.n 355898 268708 (CertBST.n 355815 426723 CertBST.e CertBST.e) CertBST.e) (CertBST.n 355930 409002 CertBST.e CertBST.e)) (CertBST.n 356154 228041 (CertBST.n 356139 395439 CertBST.e CertBST.e) (CertBST.n 356167 389136 CertBST.e CertBST.e)))) (CertBST.n 357595 408100 (CertBST.n 357238 430617 (CertBST.n 356967 278619 (CertBST.n 356859 395813 (CertBST.n 356714 559251 CertBST.e CertBST.e) CertBST.e) (CertBST.n 357065 280742 CertBST.e CertBST.e)) (CertBST.n 357305 230219 (CertBST.n 357294 550781 CertBST.e CertBST.e) (CertBST.n 357590 273372 CertBST.e CertBST.e))) (CertBST.n 357927 389279 (CertBST.n 357838 408771 (CertBST.n 357813 502128 (CertBST.n 357597 556204 CertBST.e CertBST.e) CertBST.e) (CertBST.n 357910 403744 CertBST.e CertBST.e)) (CertBST.n 358013 542762 (CertBST.n 357998 260700 CertBST.e CertBST.e) (CertBST.n 358391 416592 CertBST.e CertBST.e))))) (CertBST.n 362037 241824 (CertBST.n 359799 277475 (CertBST.n 359287 394812 (CertBST.n 359037 265485 (CertBST.n 358934 511148 (CertBST.n 358710 403623 CertBST.e CertBST.e) CertBST.e) (CertBST.n 359067 391457 CertBST.e CertBST.e)) (CertBST.n 359719 543851 (CertBST.n 359669 249887 CertBST.e CertBST.e) (CertBST.n 359782 263186 CertBST.e CertBST.e))) (CertBST.n 361862 242913 (CertBST.n 360107 561594 (CertBST.n 360085 276331 (CertBST.n 359981 537614 CertBST.e CertBST.e) CertBST.e) (CertBST.n 360373 517715 CertBST.e CertBST.e)) (CertBST.n 361913 389961 (CertBST.n 361909 391050 CertBST.e CertBST.e) (CertBST.n 361917 388872 CertBST.e CertBST.e)))) (CertBST.n 362125 571758 (CertBST.n 362105 385572 (CertBST.n 362094 256311 (CertBST.n 362089 509036 (CertBST.n 362041 240735 CertBST.e CertBST.e) CertBST.e) (CertBST.n 362101 386661 CertBST.e CertBST.e)) (CertBST.n 362109 384483 (CertBST.n 362106 570020 CertBST.e CertBST.e) (CertBST.n 362121 572847 CertBST.e CertBST.e))) (CertBST.n 362153 286440 (CertBST.n 362141 430188 (CertBST.n 362137 428010 (CertBST.n 362133 429099 CertBST.e CertBST.e) CertBST.e) (CertBST.n 362149 284262 CertBST.e CertBST.e)) (CertBST.n 362165 2112 (CertBST.n 362157 285351 CertBST.e CertBST.e) (CertBST.n 362166 280995 CertBST.e CertBST.e)))))) (CertBST.n 364907 386133 (CertBST.n 362810 556226 (CertBST.n 362199 506550 (CertBST.n 362174 567402 (CertBST.n 362171 423654 (CertBST.n 362170 425832 (CertBST.n 362169 3201 CertBST.e CertBST.e) CertBST.e) (CertBST.n 362173 4290 CertBST.e CertBST.e)) (CertBST.n 362197 220143 (CertBST.n 362175 568491 CertBST.e CertBST.e) (CertBST.n 362198 364980 CertBST.e CertBST.e))) (CertBST.n 362341 407946 (CertBST.n 362237 529320 (CertBST.n 362233 530409 (CertBST.n 362229 528231 CertBST.e CertBST.e) CertBST.e) (CertBST.n 362271 567809 CertBST.e CertBST.e)) (CertBST.n 362425 534798 (CertBST.n 362421 532620 CertBST.e CertBST.e) (CertBST.n 362429 533709 CertBST.e CertBST.e)))) (CertBST.n 363942 424622 (CertBST.n 363294 412544 (CertBST.n 363225 263285 (CertBST.n 362953 396000 (CertBST.n 362903 274131 CertBST.e CertBST.e) CertBST.e) (CertBST.n 363259 572352 CertBST.e CertBST.e)) (CertBST.n 363518 426459 (CertBST.n 363447 547492 CertBST.e CertBST.e) (CertBST.n 363925 424391 CertBST.e CertBST.e))) (CertBST.n 364221 251691 (CertBST.n 364213 250602 (CertBST.n 364117 426338 (CertBST.n 364023 424182 CertBST.e CertBST.e) CertBST.e) (CertBST.n 364217 249513 CertBST.e CertBST.e)) (CertBST.n 364413 520641 (CertBST.n 364279 569019 CertBST.e CertBST.e) (CertBST.n 364903 241296 CertBST.e CertBST.e))))) (CertBST.n 366025 246774 (CertBST.n 365270 482592 (CertBST.n 365003 502491 (CertBST.n 364991 268741 (CertBST.n 364985 404646 (CertBST.n 364911 530970 CertBST.e CertBST.e) CertBST.e) (CertBST.n 365001 533181 CertBST.e CertBST.e)) (CertBST.n 365161 548592 (CertBST.n 365149 394647 CertBST.e CertBST.e) (CertBST.n 365269 480414 CertBST.e CertBST.e))) (CertBST.n 365783 382371 (CertBST.n 365781 381282 (CertBST.n 365749 561341 (CertBST.n 365271 481503 CertBST.e CertBST.e) CertBST.e) (CertBST.n 365782 380193 CertBST.e CertBST.e)) (CertBST.n 365949 560681 (CertBST.n 365946 424611 CertBST.e CertBST.e) (CertBST.n 366014 271931 CertBST.e CertBST.e)))) (CertBST.n 366167 377982 (CertBST.n 366103 519552 (CertBST.n 366039 523941 (CertBST.n 366038 525030 (CertBST.n 366037 526119 CertBST.e CertBST.e) CertBST.e) (CertBST.n 366075 402314 CertBST.e CertBST.e)) (CertBST.n 366165 376893 (CertBST.n 366127 212795 CertBST.e CertBST.e) (CertBST.n 366166 375804 CertBST.e CertBST.e))) (CertBST.n 366261 541398 (CertBST.n 366230 234234 (CertBST.n 366229 232056 (CertBST.n 366190 542718 CertBST.e CertBST.e) CertBST.e) (CertBST.n 366231 233145 CertBST.e CertBST.e)) (CertBST.n 366269 542487 (CertBST.n 366265 543576 CertBST.e CertBST.e) (CertBST.n 366278 229845 CertBST.e CertBST.e)))))))
private def certSub23 : CertBST := (CertBST.n 370235 285945 (CertBST.n 367317 338844 (CertBST.n 366549 236445 (CertBST.n 366303 369204 (CertBST.n 366298 511863 (CertBST.n 366295 3828 (CertBST.n 366294 2739 (CertBST.n 366293 1650 CertBST.e CertBST.e) CertBST.e) (CertBST.n 366297 512952 CertBST.e CertBST.e)) (CertBST.n 366301 368115 (CertBST.n 366299 510774 CertBST.e CertBST.e) (CertBST.n 366302 367026 CertBST.e CertBST.e))) (CertBST.n 366326 371415 (CertBST.n 366311 515163 (CertBST.n 366310 516252 (CertBST.n 366309 517341 CertBST.e CertBST.e) CertBST.e) (CertBST.n 366325 372504 CertBST.e CertBST.e)) (CertBST.n 366438 559086 (CertBST.n 366327 373593 CertBST.e CertBST.e) (CertBST.n 366470 367356 CertBST.e CertBST.e)))) (CertBST.n 367051 271656 (CertBST.n 366823 417527 (CertBST.n 366589 565983 (CertBST.n 366551 237534 (CertBST.n 366550 238623 CertBST.e CertBST.e) CertBST.e) (CertBST.n 366778 260678 CertBST.e CertBST.e)) (CertBST.n 366985 574497 (CertBST.n 366921 284823 CertBST.e CertBST.e) (CertBST.n 367049 1925 CertBST.e CertBST.e))) (CertBST.n 367097 425271 (CertBST.n 367081 280434 (CertBST.n 367065 570108 (CertBST.n 367053 565719 CertBST.e CertBST.e) CertBST.e) (CertBST.n 367082 519915 CertBST.e CertBST.e)) (CertBST.n 367270 428516 (CertBST.n 367151 559394 CertBST.e CertBST.e) (CertBST.n 367305 242385 CertBST.e CertBST.e))))) (CertBST.n 369078 566060 (CertBST.n 368073 391611 (CertBST.n 367614 568029 (CertBST.n 367418 408936 (CertBST.n 367319 336666 (CertBST.n 367318 337755 CertBST.e CertBST.e) CertBST.e) (CertBST.n 367561 528792 CertBST.e CertBST.e)) (CertBST.n 367995 265364 (CertBST.n 367855 256355 CertBST.e CertBST.e) (CertBST.n 368046 569976 CertBST.e CertBST.e))) (CertBST.n 368477 572561 (CertBST.n 368342 192918 (CertBST.n 368341 194007 (CertBST.n 368279 520905 CertBST.e CertBST.e) CertBST.e) (CertBST.n 368343 195096 CertBST.e CertBST.e)) (CertBST.n 369005 413633 (CertBST.n 368501 264297 CertBST.e CertBST.e) (CertBST.n 369035 202917 CertBST.e CertBST.e)))) (CertBST.n 369355 493713 (CertBST.n 369115 524205 (CertBST.n 369097 524436 (CertBST.n 369095 378246 (CertBST.n 369079 385946 CertBST.e CertBST.e) CertBST.e) (CertBST.n 369099 3707 CertBST.e CertBST.e)) (CertBST.n 369131 237798 (CertBST.n 369130 424512 CertBST.e CertBST.e) (CertBST.n 369147 382635 CertBST.e CertBST.e))) (CertBST.n 370014 542850 (CertBST.n 370006 256443 (CertBST.n 369895 428703 (CertBST.n 369877 265397 CertBST.e CertBST.e) CertBST.e) (CertBST.n 370010 398013 CertBST.e CertBST.e)) (CertBST.n 370123 211695 (CertBST.n 370101 503184 CertBST.e CertBST.e) (CertBST.n 370203 430782 CertBST.e CertBST.e)))))) (CertBST.n 371711 255288 (CertBST.n 370937 551793 (CertBST.n 370379 529914 (CertBST.n 370357 254991 (CertBST.n 370286 397881 (CertBST.n 370282 234542 (CertBST.n 370251 243507 CertBST.e CertBST.e) CertBST.e) (CertBST.n 370315 385077 CertBST.e CertBST.e)) (CertBST.n 370365 256080 (CertBST.n 370361 253902 CertBST.e CertBST.e) (CertBST.n 370367 364199 CertBST.e CertBST.e))) (CertBST.n 370587 560593 (CertBST.n 370391 507639 (CertBST.n 370390 362802 (CertBST.n 370389 221232 CertBST.e CertBST.e) CertBST.e) (CertBST.n 370507 368511 CertBST.e CertBST.e)) (CertBST.n 370661 397958 (CertBST.n 370617 502458 CertBST.e CertBST.e) (CertBST.n 370686 563640 CertBST.e CertBST.e)))) (CertBST.n 371582 413292 (CertBST.n 371291 245465 (CertBST.n 371147 356532 (CertBST.n 371145 251163 (CertBST.n 370998 264990 CertBST.e CertBST.e) CertBST.e) (CertBST.n 371198 417681 CertBST.e CertBST.e)) (CertBST.n 371518 554862 (CertBST.n 371454 272844 CertBST.e CertBST.e) (CertBST.n 371578 400224 CertBST.e CertBST.e))) (CertBST.n 371702 404514 (CertBST.n 371678 408903 (CertBST.n 371662 550473 (CertBST.n 371646 268455 CertBST.e CertBST.e) CertBST.e) (CertBST.n 371694 264066 CertBST.e CertBST.e)) (CertBST.n 371709 541695 (CertBST.n 371706 259677 CertBST.e CertBST.e) (CertBST.n 371710 4004 CertBST.e CertBST.e))))) (CertBST.n 373870 535392 (CertBST.n 373117 391116 (CertBST.n 372423 555082 (CertBST.n 372171 498102 (CertBST.n 372046 563750 (CertBST.n 371901 564135 CertBST.e CertBST.e) CertBST.e) (CertBST.n 372379 426294 CertBST.e CertBST.e)) (CertBST.n 372650 389235 (CertBST.n 372551 533973 CertBST.e CertBST.e) (CertBST.n 372734 277233 CertBST.e CertBST.e))) (CertBST.n 373245 388938 (CertBST.n 373183 282887 (CertBST.n 373181 390027 (CertBST.n 373145 276243 CertBST.e CertBST.e) CertBST.e) (CertBST.n 373195 216084 CertBST.e CertBST.e)) (CertBST.n 373447 265496 (CertBST.n 373358 393492 CertBST.e CertBST.e) (CertBST.n 373639 551595 CertBST.e CertBST.e)))) (CertBST.n 374350 287034 (CertBST.n 374063 359469 (CertBST.n 373974 271194 (CertBST.n 373941 412511 (CertBST.n 373913 569987 CertBST.e CertBST.e) CertBST.e) (CertBST.n 374047 214632 CertBST.e CertBST.e)) (CertBST.n 374126 245718 (CertBST.n 374107 426800 CertBST.e CertBST.e) (CertBST.n 374318 386166 CertBST.e CertBST.e))) (CertBST.n 374382 2981 (CertBST.n 374378 569052 (CertBST.n 374374 282645 (CertBST.n 374366 428604 CertBST.e CertBST.e) CertBST.e) (CertBST.n 374381 419826 CertBST.e CertBST.e)) (CertBST.n 374398 573441 (CertBST.n 374383 564663 CertBST.e CertBST.e) (CertBST.n 374446 241329 CertBST.e CertBST.e)))))))
private def certSub24 : CertBST := (CertBST.n 384151 228162 (CertBST.n 379294 569415 (CertBST.n 375607 486057 (CertBST.n 374967 537636 (CertBST.n 374487 508728 (CertBST.n 374485 219054 (CertBST.n 374461 397650 (CertBST.n 374457 398739 CertBST.e CertBST.e) CertBST.e) (CertBST.n 374486 363891 CertBST.e CertBST.e)) (CertBST.n 374686 563904 (CertBST.n 374638 390555 (CertBST.n 374510 531003 CertBST.e CertBST.e) CertBST.e) (CertBST.n 374743 400400 CertBST.e CertBST.e))) (CertBST.n 375269 400169 (CertBST.n 375022 211706 (CertBST.n 374975 396066 (CertBST.n 374971 251229 CertBST.e CertBST.e) CertBST.e) (CertBST.n 375241 537570 CertBST.e CertBST.e)) (CertBST.n 375514 359403 (CertBST.n 375406 251922 CertBST.e CertBST.e) (CertBST.n 375526 547415 CertBST.e CertBST.e)))) (CertBST.n 376678 570317 (CertBST.n 376201 555984 (CertBST.n 375806 281622 (CertBST.n 375721 429869 (CertBST.n 375657 412456 CertBST.e CertBST.e) CertBST.e) (CertBST.n 375914 372867 CertBST.e CertBST.e)) (CertBST.n 376430 538329 (CertBST.n 376297 276254 CertBST.e CertBST.e) (CertBST.n 376622 243287 CertBST.e CertBST.e))) (CertBST.n 378725 552783 (CertBST.n 378557 567534 (CertBST.n 378553 425964 (CertBST.n 378549 281127 CertBST.e CertBST.e) CertBST.e) (CertBST.n 378661 254540 CertBST.e CertBST.e)) (CertBST.n 378825 377201 (CertBST.n 378726 503613 CertBST.e CertBST.e) (CertBST.n 379293 424578 CertBST.e CertBST.e))))) (CertBST.n 381933 542729 (CertBST.n 380567 526614 (CertBST.n 380271 425645 (CertBST.n 379813 530882 (CertBST.n 379303 399311 (CertBST.n 379295 283008 CertBST.e CertBST.e) CertBST.e) (CertBST.n 379817 407033 CertBST.e CertBST.e)) (CertBST.n 380447 393789 (CertBST.n 380315 422103 CertBST.e CertBST.e) (CertBST.n 380537 261008 CertBST.e CertBST.e))) (CertBST.n 380857 223773 (CertBST.n 380822 420057 (CertBST.n 380646 539836 (CertBST.n 380607 276012 CertBST.e CertBST.e) CertBST.e) (CertBST.n 380846 228008 CertBST.e CertBST.e)) (CertBST.n 381590 369611 (CertBST.n 381418 278553 CertBST.e CertBST.e) (CertBST.n 381591 377388 CertBST.e CertBST.e)))) (CertBST.n 382679 506517 (CertBST.n 382615 232551 (CertBST.n 382263 541926 (CertBST.n 382166 273405 (CertBST.n 382055 278201 CertBST.e CertBST.e) CertBST.e) (CertBST.n 382553 277409 CertBST.e CertBST.e)) (CertBST.n 382677 220110 (CertBST.n 382670 560373 CertBST.e CertBST.e) (CertBST.n 382678 364947 CertBST.e CertBST.e))) (CertBST.n 383629 367466 (CertBST.n 383407 402534 (CertBST.n 383102 265287 (CertBST.n 382926 425491 CertBST.e CertBST.e) CertBST.e) (CertBST.n 383433 398937 CertBST.e CertBST.e)) (CertBST.n 383711 550682 (CertBST.n 383639 522225 CertBST.e CertBST.e) (CertBST.n 383719 269720 CertBST.e CertBST.e)))))) (CertBST.n 386026 556182 (CertBST.n 384919 517836 (CertBST.n 384663 1529 (CertBST.n 384599 368610 (CertBST.n 384379 489368 (CertBST.n 384349 367455 (CertBST.n 384294 212762 CertBST.e CertBST.e) CertBST.e) (CertBST.n 384407 372999 CertBST.e CertBST.e)) (CertBST.n 384661 210606 (CertBST.n 384647 509058 CertBST.e CertBST.e) (CertBST.n 384662 500280 CertBST.e CertBST.e))) (CertBST.n 384713 556952 (CertBST.n 384679 364221 (CertBST.n 384671 214995 (CertBST.n 384667 359832 CertBST.e CertBST.e) CertBST.e) (CertBST.n 384695 219384 CertBST.e CertBST.e)) (CertBST.n 384730 276441 (CertBST.n 384727 513447 CertBST.e CertBST.e) (CertBST.n 384879 216744 CertBST.e CertBST.e)))) (CertBST.n 385514 3058 (CertBST.n 385483 220473 (CertBST.n 384998 282491 (CertBST.n 384971 560648 (CertBST.n 384954 280346 CertBST.e CertBST.e) CertBST.e) (CertBST.n 385450 406956 CertBST.e CertBST.e)) (CertBST.n 385510 285054 (CertBST.n 385498 260997 CertBST.e CertBST.e) (CertBST.n 385513 280665 CertBST.e CertBST.e))) (CertBST.n 385770 269775 (CertBST.n 385530 402567 (CertBST.n 385518 429891 (CertBST.n 385515 425502 CertBST.e CertBST.e) CertBST.e) (CertBST.n 385621 284999 CertBST.e CertBST.e)) (CertBST.n 385974 255365 (CertBST.n 385773 426228 CertBST.e CertBST.e) (CertBST.n 385982 552981 CertBST.e CertBST.e))))) (CertBST.n 387879 564894 (CertBST.n 386987 285758 (CertBST.n 386538 415734 (CertBST.n 386485 504273 (CertBST.n 386265 416438 (CertBST.n 386262 271227 CertBST.e CertBST.e) CertBST.e) (CertBST.n 386487 416504 CertBST.e CertBST.e)) (CertBST.n 386807 565587 (CertBST.n 386678 207273 CertBST.e CertBST.e) (CertBST.n 386847 365222 CertBST.e CertBST.e))) (CertBST.n 387562 560571 (CertBST.n 387405 258599 (CertBST.n 387382 551397 (CertBST.n 387357 385913 CertBST.e CertBST.e) CertBST.e) (CertBST.n 387502 568271 CertBST.e CertBST.e)) (CertBST.n 387702 556886 (CertBST.n 387575 261096 CertBST.e CertBST.e) (CertBST.n 387831 282821 CertBST.e CertBST.e)))) (CertBST.n 388206 522126 (CertBST.n 388039 282876 (CertBST.n 387975 569283 (CertBST.n 387911 424446 (CertBST.n 387895 278487 CertBST.e CertBST.e) CertBST.e) (CertBST.n 388010 534336 CertBST.e CertBST.e)) (CertBST.n 388198 232452 (CertBST.n 388094 286011 CertBST.e CertBST.e) (CertBST.n 388202 377289 CertBST.e CertBST.e))) (CertBST.n 388759 381777 (CertBST.n 388586 274164 (CertBST.n 388573 245586 (CertBST.n 388383 404547 CertBST.e CertBST.e) CertBST.e) (CertBST.n 388735 515526 CertBST.e CertBST.e)) (CertBST.n 388935 247566 (CertBST.n 388782 412203 CertBST.e CertBST.e) (CertBST.n 388985 565928 CertBST.e CertBST.e)))))))
private def certSub25 : CertBST := (CertBST.n 405306 250976 (CertBST.n 393119 277046 (CertBST.n 391034 421850 (CertBST.n 390358 2046 (CertBST.n 390294 271326 (CertBST.n 389887 411400 (CertBST.n 389610 420123 (CertBST.n 389542 389213 CertBST.e CertBST.e) CertBST.e) (CertBST.n 390059 551441 CertBST.e CertBST.e)) (CertBST.n 390333 285725 (CertBST.n 390299 552926 CertBST.e CertBST.e) (CertBST.n 390357 284328 CertBST.e CertBST.e))) (CertBST.n 390523 498080 (CertBST.n 390366 386727 (CertBST.n 390362 528297 (CertBST.n 390359 429165 CertBST.e CertBST.e) CertBST.e) (CertBST.n 390374 532686 CertBST.e CertBST.e)) (CertBST.n 390766 402270 (CertBST.n 390614 271293 CertBST.e CertBST.e) (CertBST.n 390870 273471 CertBST.e CertBST.e)))) (CertBST.n 392730 404789 (CertBST.n 391589 412445 (CertBST.n 391382 272349 (CertBST.n 391126 272382 (CertBST.n 391097 413259 CertBST.e CertBST.e) CertBST.e) (CertBST.n 391515 263318 CertBST.e CertBST.e)) (CertBST.n 391773 420794 (CertBST.n 391711 263945 CertBST.e CertBST.e) (CertBST.n 392406 273438 CertBST.e CertBST.e))) (CertBST.n 392958 402501 (CertBST.n 392891 286088 (CertBST.n 392862 276056 (CertBST.n 392855 236940 CertBST.e CertBST.e) CertBST.e) (CertBST.n 392921 390291 CertBST.e CertBST.e)) (CertBST.n 393031 412368 (CertBST.n 393014 563420 CertBST.e CertBST.e) (CertBST.n 393033 420079 CertBST.e CertBST.e))))) (CertBST.n 402715 250932 (CertBST.n 400669 245531 (CertBST.n 400118 387068 (CertBST.n 400070 417120 (CertBST.n 399993 281435 (CertBST.n 399838 546051 CertBST.e CertBST.e) CertBST.e) (CertBST.n 400071 558690 CertBST.e CertBST.e)) (CertBST.n 400329 374088 (CertBST.n 400158 278531 CertBST.e CertBST.e) (CertBST.n 400599 568172 CertBST.e CertBST.e))) (CertBST.n 401142 572088 (CertBST.n 401022 269830 (CertBST.n 400889 512193 (CertBST.n 400686 563981 CertBST.e CertBST.e) CertBST.e) (CertBST.n 401047 249876 CertBST.e CertBST.e)) (CertBST.n 401342 421938 (CertBST.n 401291 398079 CertBST.e CertBST.e) (CertBST.n 402662 256410 CertBST.e CertBST.e)))) (CertBST.n 403401 369699 (CertBST.n 403191 561198 (CertBST.n 403039 269742 (CertBST.n 402903 559119 (CertBST.n 402863 422213 CertBST.e CertBST.e) CertBST.e) (CertBST.n 403127 572451 CertBST.e CertBST.e)) (CertBST.n 403311 412500 (CertBST.n 403291 282744 CertBST.e CertBST.e) (CertBST.n 403322 267674 CertBST.e CertBST.e))) (CertBST.n 404985 225786 (CertBST.n 404767 400158 (CertBST.n 404599 538703 (CertBST.n 403430 223674 CertBST.e CertBST.e) CertBST.e) (CertBST.n 404783 355421 CertBST.e CertBST.e)) (CertBST.n 405119 511137 (CertBST.n 405051 234762 CertBST.e CertBST.e) (CertBST.n 405175 430881 CertBST.e CertBST.e)))))) (CertBST.n 411621 246741 (CertBST.n 408046 537416 (CertBST.n 405478 513348 (CertBST.n 405449 511269 (CertBST.n 405422 254144 (CertBST.n 405406 282788 (CertBST.n 405319 251955 CertBST.e CertBST.e) CertBST.e) (CertBST.n 405434 552937 CertBST.e CertBST.e)) (CertBST.n 405467 232353 (CertBST.n 405463 522027 CertBST.e CertBST.e) (CertBST.n 405471 377190 CertBST.e CertBST.e))) (CertBST.n 407418 285021 (CertBST.n 407289 566005 (CertBST.n 407087 394658 (CertBST.n 406921 542751 CertBST.e CertBST.e) CertBST.e) (CertBST.n 407414 574695 CertBST.e CertBST.e)) (CertBST.n 407706 265430 (CertBST.n 407422 429858 CertBST.e CertBST.e) (CertBST.n 407967 259655 CertBST.e CertBST.e)))) (CertBST.n 411366 541827 (CertBST.n 411229 402655 (CertBST.n 408502 271601 (CertBST.n 408282 360525 (CertBST.n 408239 408067 CertBST.e CertBST.e) CertBST.e) (CertBST.n 408521 515658 CertBST.e CertBST.e)) (CertBST.n 411302 256388 (CertBST.n 411293 572726 CertBST.e CertBST.e) (CertBST.n 411349 400356 CertBST.e CertBST.e))) (CertBST.n 411606 429627 (CertBST.n 411541 395967 (CertBST.n 411503 552948 (CertBST.n 411477 537537 CertBST.e CertBST.e) CertBST.e) (CertBST.n 411605 1958 CertBST.e CertBST.e)) (CertBST.n 411609 242352 (CertBST.n 411607 284790 CertBST.e CertBST.e) (CertBST.n 411613 528759 CertBST.e CertBST.e))))) (CertBST.n 413109 550451 (CertBST.n 412090 367554 (CertBST.n 412059 521169 (CertBST.n 412023 390258 (CertBST.n 411963 525558 (CertBST.n 411637 533148 CertBST.e CertBST.e) CertBST.e) (CertBST.n 412027 239151 CertBST.e CertBST.e)) (CertBST.n 412087 230373 (CertBST.n 412075 376332 CertBST.e CertBST.e) (CertBST.n 412089 512391 CertBST.e CertBST.e))) (CertBST.n 412134 520949 (CertBST.n 412122 399355 (CertBST.n 412095 371943 (CertBST.n 412091 2585 CertBST.e CertBST.e) CertBST.e) (CertBST.n 412126 541662 CertBST.e CertBST.e)) (CertBST.n 412603 381513 (CertBST.n 412155 380721 CertBST.e CertBST.e) (CertBST.n 412629 258456 CertBST.e CertBST.e)))) (CertBST.n 415209 278652 (CertBST.n 414174 250866 (CertBST.n 413385 241076 (CertBST.n 413177 516582 (CertBST.n 413115 199650 CertBST.e CertBST.e) CertBST.e) (CertBST.n 414134 431156 CertBST.e CertBST.e)) (CertBST.n 414838 426635 (CertBST.n 414186 561572 CertBST.e CertBST.e) (CertBST.n 415198 395703 CertBST.e CertBST.e))) (CertBST.n 415591 403370 (CertBST.n 415546 268367 (CertBST.n 415305 552651 (CertBST.n 415262 569393 CertBST.e CertBST.e) CertBST.e) (CertBST.n 415575 260931 CertBST.e CertBST.e)) (CertBST.n 415599 263274 (CertBST.n 415598 245454 CertBST.e CertBST.e) (CertBST.n 415671 403590 CertBST.e CertBST.e)))))))
private def certSub26 : CertBST := (CertBST.n 421023 277002 (CertBST.n 419046 565917 (CertBST.n 416749 561638 (CertBST.n 416218 281589 (CertBST.n 416158 529947 (CertBST.n 416030 385110 (CertBST.n 415966 532884 (CertBST.n 415851 420387 CertBST.e CertBST.e) CertBST.e) (CertBST.n 416094 243540 CertBST.e CertBST.e)) (CertBST.n 416206 285978 (CertBST.n 416187 204039 CertBST.e CertBST.e) (CertBST.n 416214 426426 CertBST.e CertBST.e))) (CertBST.n 416254 430815 (CertBST.n 416223 277200 (CertBST.n 416222 4037 (CertBST.n 416221 563607 CertBST.e CertBST.e) CertBST.e) (CertBST.n 416238 572385 CertBST.e CertBST.e)) (CertBST.n 416559 286913 (CertBST.n 416478 391314 CertBST.e CertBST.e) (CertBST.n 416734 246477 CertBST.e CertBST.e)))) (CertBST.n 417375 557282 (CertBST.n 417246 537273 (CertBST.n 417150 245432 (CertBST.n 416926 285252 (CertBST.n 416919 252120 CertBST.e CertBST.e) CertBST.e) (CertBST.n 417178 268290 CertBST.e CertBST.e)) (CertBST.n 417306 230175 (CertBST.n 417269 541673 CertBST.e CertBST.e) (CertBST.n 417307 371745 CertBST.e CertBST.e))) (CertBST.n 418733 278432 (CertBST.n 418557 239085 (CertBST.n 417415 398222 (CertBST.n 417381 548207 CertBST.e CertBST.e) CertBST.e) (CertBST.n 418671 403722 CertBST.e CertBST.e)) (CertBST.n 418967 534138 (CertBST.n 418927 254496 CertBST.e CertBST.e) (CertBST.n 419030 421080 CertBST.e CertBST.e))))) (CertBST.n 419797 552519 (CertBST.n 419631 394944 (CertBST.n 419415 564531 (CertBST.n 419195 410916 (CertBST.n 419189 254243 (CertBST.n 419183 544170 CertBST.e CertBST.e) CertBST.e) (CertBST.n 419253 503151 CertBST.e CertBST.e)) (CertBST.n 419494 225885 (CertBST.n 419439 399333 CertBST.e CertBST.e) (CertBST.n 419575 416361 CertBST.e CertBST.e))) (CertBST.n 419694 574893 (CertBST.n 419691 569184 (CertBST.n 419687 282777 (CertBST.n 419679 428736 CertBST.e CertBST.e) CertBST.e) (CertBST.n 419693 285219 CertBST.e CertBST.e)) (CertBST.n 419711 573573 (CertBST.n 419695 1903 CertBST.e CertBST.e) (CertBST.n 419759 250107 CertBST.e CertBST.e)))) (CertBST.n 420470 281468 (CertBST.n 420150 269379 (CertBST.n 419991 389301 (CertBST.n 419823 539781 (CertBST.n 419817 491502 CertBST.e CertBST.e) CertBST.e) (CertBST.n 420143 411367 CertBST.e CertBST.e)) (CertBST.n 420283 345609 (CertBST.n 420205 504647 CertBST.e CertBST.e) (CertBST.n 420318 400092 CertBST.e CertBST.e))) (CertBST.n 421013 272613 (CertBST.n 420809 520047 (CertBST.n 420719 258885 (CertBST.n 420679 273966 CertBST.e CertBST.e) CertBST.e) (CertBST.n 420831 534204 CertBST.e CertBST.e)) (CertBST.n 421015 4235 (CertBST.n 421014 559020 CertBST.e CertBST.e) (CertBST.n 421019 421839 CertBST.e CertBST.e)))))) (CertBST.n 425575 408122 (CertBST.n 423126 414942 (CertBST.n 421743 548559 (CertBST.n 421271 384912 (CertBST.n 421151 255321 (CertBST.n 421079 572187 (CertBST.n 421047 281391 CertBST.e CertBST.e) CertBST.e) (CertBST.n 421159 365288 CertBST.e CertBST.e)) (CertBST.n 421503 369567 (CertBST.n 421497 269489 CertBST.e CertBST.e) (CertBST.n 421527 529749 CertBST.e CertBST.e))) (CertBST.n 422359 263307 (CertBST.n 422303 263230 (CertBST.n 421879 539528 (CertBST.n 421783 243342 CertBST.e CertBST.e) CertBST.e) (CertBST.n 422333 385638 CertBST.e CertBST.e)) (CertBST.n 422527 416724 (CertBST.n 422397 384549 CertBST.e CertBST.e) (CertBST.n 422838 268675 CertBST.e CertBST.e)))) (CertBST.n 424379 490446 (CertBST.n 423870 245498 (CertBST.n 423791 408111 (CertBST.n 423766 204050 (CertBST.n 423614 237996 CertBST.e CertBST.e) CertBST.e) (CertBST.n 423869 271997 CertBST.e CertBST.e)) (CertBST.n 424058 274142 (CertBST.n 423893 262845 CertBST.e CertBST.e) (CertBST.n 424249 265067 CertBST.e CertBST.e))) (CertBST.n 424666 359436 (CertBST.n 424606 419672 (CertBST.n 424414 255255 (CertBST.n 424405 264330 CertBST.e CertBST.e) CertBST.e) (CertBST.n 424613 428384 CertBST.e CertBST.e)) (CertBST.n 424733 570515 (CertBST.n 424730 421916 CertBST.e CertBST.e) (CertBST.n 425111 393690 CertBST.e CertBST.e))))) (CertBST.n 430697 403755 (CertBST.n 428389 381315 (CertBST.n 427709 568590 (CertBST.n 427701 282183 (CertBST.n 425966 277079 (CertBST.n 425643 416757 CertBST.e CertBST.e) CertBST.e) (CertBST.n 427705 423753 CertBST.e CertBST.e)) (CertBST.n 427989 267234 (CertBST.n 427933 394757 CertBST.e CertBST.e) (CertBST.n 428030 425183 CertBST.e CertBST.e))) (CertBST.n 430525 428076 (CertBST.n 429413 380226 (CertBST.n 428918 568062 (CertBST.n 428475 494835 CertBST.e CertBST.e) CertBST.e) (CertBST.n 429478 550759 CertBST.e CertBST.e)) (CertBST.n 430570 406604 (CertBST.n 430537 543015 CertBST.e CertBST.e) (CertBST.n 430589 430254 CertBST.e CertBST.e)))) (CertBST.n 432606 404481 (CertBST.n 431831 507573 (CertBST.n 431829 221166 (CertBST.n 431786 413578 (CertBST.n 431033 565026 CertBST.e CertBST.e) CertBST.e) (CertBST.n 431830 362736 CertBST.e CertBST.e)) (CertBST.n 432473 561429 (CertBST.n 432102 285791 CertBST.e CertBST.e) (CertBST.n 432585 258489 CertBST.e CertBST.e))) (CertBST.n 433829 557018 (CertBST.n 432925 563552 (CertBST.n 432858 360558 (CertBST.n 432711 550341 CertBST.e CertBST.e) CertBST.e) (CertBST.n 433069 574937 CertBST.e CertBST.e)) (CertBST.n 434037 409134 (CertBST.n 433894 211662 CertBST.e CertBST.e) (CertBST.n 434041 241142 CertBST.e CertBST.e)))))))
private def certSub27 : CertBST := (CertBST.n 440701 424776 (CertBST.n 438713 416064 (CertBST.n 437403 380655 (CertBST.n 436079 267663 (CertBST.n 435098 252065 (CertBST.n 434798 415349 (CertBST.n 434685 285417 (CertBST.n 434650 517704 CertBST.e CertBST.e) CertBST.e) (CertBST.n 434906 228030 CertBST.e CertBST.e)) (CertBST.n 435959 271524 (CertBST.n 435418 522093 CertBST.e CertBST.e) (CertBST.n 436071 557249 CertBST.e CertBST.e))) (CertBST.n 437114 541794 (CertBST.n 436827 565994 (CertBST.n 436517 403711 (CertBST.n 436442 232419 CertBST.e CertBST.e) CertBST.e) (CertBST.n 436954 358380 CertBST.e CertBST.e)) (CertBST.n 437246 386958 (CertBST.n 437193 233640 CertBST.e CertBST.e) (CertBST.n 437399 256509 CertBST.e CertBST.e)))) (CertBST.n 437981 250162 (CertBST.n 437662 572682 (CertBST.n 437483 280610 (CertBST.n 437466 377256 (CertBST.n 437437 563046 CertBST.e CertBST.e) CertBST.e) (CertBST.n 437535 541728 CertBST.e CertBST.e)) (CertBST.n 437887 224730 (CertBST.n 437851 574376 CertBST.e CertBST.e) (CertBST.n 437913 413171 CertBST.e CertBST.e))) (CertBST.n 438251 272789 (CertBST.n 438215 532994 (CertBST.n 438186 534072 (CertBST.n 437989 422246 CertBST.e CertBST.e) CertBST.e) (CertBST.n 438247 548526 CertBST.e CertBST.e)) (CertBST.n 438701 416031 (CertBST.n 438265 378312 CertBST.e CertBST.e) (CertBST.n 438709 414975 CertBST.e CertBST.e))))) (CertBST.n 439226 547140 (CertBST.n 438782 558756 (CertBST.n 438765 560868 (CertBST.n 438719 415008 (CertBST.n 438718 417186 (CertBST.n 438717 3135 CertBST.e CertBST.e) CertBST.e) (CertBST.n 438749 559779 CertBST.e CertBST.e)) (CertBST.n 438777 560901 (CertBST.n 438773 559812 CertBST.e CertBST.e) (CertBST.n 438781 4224 CertBST.e CertBST.e))) (CertBST.n 439177 538362 (CertBST.n 438909 565224 (CertBST.n 438871 399014 (CertBST.n 438783 559845 CertBST.e CertBST.e) CertBST.e) (CertBST.n 439002 360591 CertBST.e CertBST.e)) (CertBST.n 439194 260733 (CertBST.n 439182 256344 CertBST.e CertBST.e) (CertBST.n 439210 402303 CertBST.e CertBST.e)))) (CertBST.n 439897 406670 (CertBST.n 439677 279939 (CertBST.n 439597 279972 (CertBST.n 439581 282150 (CertBST.n 439229 419298 CertBST.e CertBST.e) CertBST.e) (CertBST.n 439609 280005 CertBST.e CertBST.e)) (CertBST.n 439741 282117 (CertBST.n 439726 217118 CertBST.e CertBST.e) (CertBST.n 439805 281028 CertBST.e CertBST.e))) (CertBST.n 440538 360624 (CertBST.n 440199 412148 (CertBST.n 440026 359502 (CertBST.n 439918 265089 CertBST.e CertBST.e) CertBST.e) (CertBST.n 440503 264198 CertBST.e CertBST.e)) (CertBST.n 440621 424809 (CertBST.n 440605 423720 CertBST.e CertBST.e) (CertBST.n 440633 424842 CertBST.e CertBST.e)))))) (CertBST.n 444702 511181 (CertBST.n 441645 569646 (CertBST.n 441046 371448 (CertBST.n 440922 238656 (CertBST.n 440829 425865 (CertBST.n 440794 359535 (CertBST.n 440765 423687 CertBST.e CertBST.e) CertBST.e) (CertBST.n 440862 254474 CertBST.e CertBST.e)) (CertBST.n 440986 525063 (CertBST.n 440942 563475 CertBST.e CertBST.e) (CertBST.n 441014 265100 CertBST.e CertBST.e))) (CertBST.n 441066 375837 (CertBST.n 441051 511896 (CertBST.n 441050 2706 (CertBST.n 441049 367059 CertBST.e CertBST.e) CertBST.e) (CertBST.n 441054 516285 CertBST.e CertBST.e)) (CertBST.n 441306 358446 (CertBST.n 441082 234267 CertBST.e CertBST.e) (CertBST.n 441629 568557 CertBST.e CertBST.e)))) (CertBST.n 441883 560175 (CertBST.n 441758 515504 (CertBST.n 441725 569613 (CertBST.n 441685 272063 (CertBST.n 441657 569679 CertBST.e CertBST.e) CertBST.e) (CertBST.n 441737 411147 CertBST.e CertBST.e)) (CertBST.n 441851 572253 (CertBST.n 441789 568524 CertBST.e CertBST.e) (CertBST.n 441853 567435 CertBST.e CertBST.e))) (CertBST.n 444151 413424 (CertBST.n 442074 358413 (CertBST.n 441975 365277 (CertBST.n 441941 538747 CertBST.e CertBST.e) CertBST.e) (CertBST.n 442278 543103 CertBST.e CertBST.e)) (CertBST.n 444373 556908 (CertBST.n 444265 555786 CertBST.e CertBST.e) (CertBST.n 444699 400202 CertBST.e CertBST.e))))) (CertBST.n 448990 259644 (CertBST.n 447335 547118 (CertBST.n 445851 277266 (CertBST.n 444878 391490 (CertBST.n 444859 349998 (CertBST.n 444777 273768 CertBST.e CertBST.e) CertBST.e) (CertBST.n 445255 286253 CertBST.e CertBST.e)) (CertBST.n 445982 260799 (CertBST.n 445878 555071 CertBST.e CertBST.e) (CertBST.n 446079 365178 CertBST.e CertBST.e))) (CertBST.n 448111 534017 (CertBST.n 447849 419727 (CertBST.n 447613 215754 (CertBST.n 447369 397925 CertBST.e CertBST.e) CertBST.e) (CertBST.n 448101 255629 CertBST.e CertBST.e)) (CertBST.n 448507 403436 (CertBST.n 448247 554994 CertBST.e CertBST.e) (CertBST.n 448859 561770 CertBST.e CertBST.e)))) (CertBST.n 450199 380457 (CertBST.n 449823 395769 (CertBST.n 449213 420827 (CertBST.n 449182 415723 (CertBST.n 448997 402347 CertBST.e CertBST.e) CertBST.e) (CertBST.n 449463 555885 CertBST.e CertBST.e)) (CertBST.n 450171 559515 (CertBST.n 449878 560252 CertBST.e CertBST.e) (CertBST.n 450175 506748 CertBST.e CertBST.e))) (CertBST.n 451734 550385 (CertBST.n 451161 282832 (CertBST.n 451050 287331 (CertBST.n 450415 214566 CertBST.e CertBST.e) CertBST.e) (CertBST.n 451199 382767 CertBST.e CertBST.e)) (CertBST.n 451945 564564 (CertBST.n 451871 246543 CertBST.e CertBST.e) (CertBST.n 452087 546216 CertBST.e CertBST.e)))))))
private def certSub28 : CertBST := (CertBST.n 457447 412115 (CertBST.n 454111 574266 (CertBST.n 453247 524337 (CertBST.n 452347 533049 (CertBST.n 452327 251031 (CertBST.n 452295 537438 (CertBST.n 452279 255420 (CertBST.n 452223 237930 CertBST.e CertBST.e) CertBST.e) (CertBST.n 452311 395868 CertBST.e CertBST.e)) (CertBST.n 452342 242253 (CertBST.n 452341 387090 CertBST.e CertBST.e) (CertBST.n 452343 2057 CertBST.e CertBST.e))) (CertBST.n 452599 259809 (CertBST.n 452478 402380 (CertBST.n 452463 557337 (CertBST.n 452351 391479 CertBST.e CertBST.e) CertBST.e) (CertBST.n 452506 555126 CertBST.e CertBST.e)) (CertBST.n 452895 532950 (CertBST.n 452761 223718 CertBST.e CertBST.e) (CertBST.n 452950 276309 CertBST.e CertBST.e)))) (CertBST.n 453759 233541 (CertBST.n 453482 218955 (CertBST.n 453374 564905 (CertBST.n 453367 550605 (CertBST.n 453334 252098 CertBST.e CertBST.e) CertBST.e) (CertBST.n 453481 508629 CertBST.e CertBST.e)) (CertBST.n 453575 280841 (CertBST.n 453483 363792 CertBST.e CertBST.e) (CertBST.n 453577 378477 CertBST.e CertBST.e))) (CertBST.n 453983 284592 (CertBST.n 453918 272877 (CertBST.n 453917 417714 (CertBST.n 453783 542916 CertBST.e CertBST.e) CertBST.e) (CertBST.n 453919 2156 CertBST.e CertBST.e)) (CertBST.n 454046 389180 (CertBST.n 454015 378378 CertBST.e CertBST.e) (CertBST.n 454047 429429 CertBST.e CertBST.e))))) (CertBST.n 454527 519948 (CertBST.n 454270 502392 (CertBST.n 454255 511170 (CertBST.n 454222 552552 (CertBST.n 454175 386991 (CertBST.n 454134 281369 CertBST.e CertBST.e) CertBST.e) (CertBST.n 454239 224763 CertBST.e CertBST.e)) (CertBST.n 454267 506781 (CertBST.n 454263 220374 CertBST.e CertBST.e) (CertBST.n 454269 215985 CertBST.e CertBST.e))) (CertBST.n 454391 409035 (CertBST.n 454335 373989 (CertBST.n 454318 267366 (CertBST.n 454271 3806 CertBST.e CertBST.e) CertBST.e) (CertBST.n 454378 282513 CertBST.e CertBST.e)) (CertBST.n 454431 242154 (CertBST.n 454399 229152 CertBST.e CertBST.e) (CertBST.n 454489 252186 CertBST.e CertBST.e)))) (CertBST.n 456041 278157 (CertBST.n 455577 256322 (CertBST.n 455165 529386 (CertBST.n 455101 530475 (CertBST.n 454537 259545 CertBST.e CertBST.e) CertBST.e) (CertBST.n 455566 551903 CertBST.e CertBST.e)) (CertBST.n 455830 416163 (CertBST.n 455598 215787 CertBST.e CertBST.e) (CertBST.n 455910 534864 CertBST.e CertBST.e))) (CertBST.n 456567 573782 (CertBST.n 456406 415041 (CertBST.n 456166 511236 (CertBST.n 456150 416130 CertBST.e CertBST.e) CertBST.e) (CertBST.n 456439 268587 CertBST.e CertBST.e)) (CertBST.n 456825 573540 (CertBST.n 456662 417219 CertBST.e CertBST.e) (CertBST.n 457434 358347 CertBST.e CertBST.e)))))) (CertBST.n 468831 252021 (CertBST.n 468315 406758 (CertBST.n 458458 272657 (CertBST.n 458089 550726 (CertBST.n 458015 537339 (CertBST.n 457702 537350 (CertBST.n 457449 259996 CertBST.e CertBST.e) CertBST.e) (CertBST.n 458071 246510 CertBST.e CertBST.e)) (CertBST.n 458367 220341 (CertBST.n 458101 416405 CertBST.e CertBST.e) (CertBST.n 458423 428945 CertBST.e CertBST.e))) (CertBST.n 466799 215688 (CertBST.n 466078 280863 (CertBST.n 458614 555104 (CertBST.n 458602 225896 CertBST.e CertBST.e) CertBST.e) (CertBST.n 466411 243254 CertBST.e CertBST.e)) (CertBST.n 468199 539825 (CertBST.n 466874 385869 CertBST.e CertBST.e) (CertBST.n 468311 252219 CertBST.e CertBST.e)))) (CertBST.n 468471 247830 (CertBST.n 468439 4136 (CertBST.n 468437 430716 (CertBST.n 468423 534237 (CertBST.n 468375 538626 CertBST.e CertBST.e) CertBST.e) (CertBST.n 468438 285879 CertBST.e CertBST.e)) (CertBST.n 468447 243441 (CertBST.n 468443 385011 CertBST.e CertBST.e) (CertBST.n 468455 389400 CertBST.e CertBST.e))) (CertBST.n 468823 538428 (CertBST.n 468667 554807 (CertBST.n 468629 229097 (CertBST.n 468571 265188 CertBST.e CertBST.e) CertBST.e) (CertBST.n 468695 398178 CertBST.e CertBST.e)) (CertBST.n 468826 247632 (CertBST.n 468825 389202 CertBST.e CertBST.e) (CertBST.n 468827 4334 CertBST.e CertBST.e))))) (CertBST.n 479709 287276 (CertBST.n 473754 413600 (CertBST.n 468951 256608 (CertBST.n 468891 547206 (CertBST.n 468859 397980 (CertBST.n 468843 542817 CertBST.e CertBST.e) CertBST.e) (CertBST.n 468921 548163 CertBST.e CertBST.e)) (CertBST.n 468969 539550 (CertBST.n 468955 402369 CertBST.e CertBST.e) (CertBST.n 473751 426239 CertBST.e CertBST.e))) (CertBST.n 477534 267608 (CertBST.n 474074 420068 (CertBST.n 474041 262878 (CertBST.n 474029 504614 CertBST.e CertBST.e) CertBST.e) (CertBST.n 477141 416460 CertBST.e CertBST.e)) (CertBST.n 478809 259622 (CertBST.n 477627 212817 CertBST.e CertBST.e) (CertBST.n 478891 428868 CertBST.e CertBST.e)))) (CertBST.n 481518 516593 (CertBST.n 480990 422169 (CertBST.n 480742 567908 (CertBST.n 480414 416922 (CertBST.n 479849 254529 CertBST.e CertBST.e) CertBST.e) (CertBST.n 480937 391347 CertBST.e CertBST.e)) (CertBST.n 481197 569294 (CertBST.n 481002 551870 CertBST.e CertBST.e) (CertBST.n 481438 272085 CertBST.e CertBST.e))) (CertBST.n 481949 535238 (CertBST.n 481822 551771 (CertBST.n 481758 550440 (CertBST.n 481705 243320 CertBST.e CertBST.e) CertBST.e) (CertBST.n 481882 404492 CertBST.e CertBST.e)) (CertBST.n 482169 274241 (CertBST.n 482025 243408 CertBST.e CertBST.e) (CertBST.n 482454 399366 CertBST.e CertBST.e)))))))
private def certSub29 : CertBST := (CertBST.n 491221 251009 (CertBST.n 487146 425447 (CertBST.n 485081 534116 (CertBST.n 483230 557370 (CertBST.n 482974 412533 (CertBST.n 482687 287342 (CertBST.n 482463 250140 (CertBST.n 482462 1870 CertBST.e CertBST.e) CertBST.e) (CertBST.n 482718 267696 CertBST.e CertBST.e)) (CertBST.n 483055 568139 (CertBST.n 482987 287298 CertBST.e CertBST.e) (CertBST.n 483183 216777 CertBST.e CertBST.e))) (CertBST.n 484965 428472 (CertBST.n 484823 554730 (CertBST.n 484789 504240 (CertBST.n 483286 529661 CertBST.e CertBST.e) CertBST.e) (CertBST.n 484894 358776 CertBST.e CertBST.e)) (CertBST.n 485038 221595 (CertBST.n 484974 508002 CertBST.e CertBST.e) (CertBST.n 485053 256575 CertBST.e CertBST.e)))) (CertBST.n 486329 267267 (CertBST.n 485751 572165 (CertBST.n 485231 416889 (CertBST.n 485211 278355 (CertBST.n 485102 363165 CertBST.e CertBST.e) CertBST.e) (CertBST.n 485610 503558 CertBST.e CertBST.e)) (CertBST.n 486105 273086 (CertBST.n 485791 424556 CertBST.e CertBST.e) (CertBST.n 486249 282524 CertBST.e CertBST.e))) (CertBST.n 486873 269478 (CertBST.n 486551 402468 (CertBST.n 486375 229218 (CertBST.n 486361 280313 CertBST.e CertBST.e) CertBST.e) (CertBST.n 486558 566148 CertBST.e CertBST.e)) (CertBST.n 487083 573705 (CertBST.n 487062 258533 CertBST.e CertBST.e) (CertBST.n 487086 407814 CertBST.e CertBST.e))))) (CertBST.n 490155 569316 (CertBST.n 488997 264099 (CertBST.n 488821 516681 (CertBST.n 487917 254276 (CertBST.n 487290 284735 (CertBST.n 487158 415778 CertBST.e CertBST.e) CertBST.e) (CertBST.n 488575 269797 CertBST.e CertBST.e)) (CertBST.n 488823 371844 (CertBST.n 488822 230274 CertBST.e CertBST.e) (CertBST.n 488863 278509 CertBST.e CertBST.e))) (CertBST.n 489705 420189 (CertBST.n 489454 394988 (CertBST.n 489365 378345 (CertBST.n 489131 282909 CertBST.e CertBST.e) CertBST.e) (CertBST.n 489465 273735 CertBST.e CertBST.e)) (CertBST.n 489947 408056 (CertBST.n 489918 277508 CertBST.e CertBST.e) (CertBST.n 489977 260018 CertBST.e CertBST.e)))) (CertBST.n 490943 221133 (CertBST.n 490906 262889 (CertBST.n 490654 421311 (CertBST.n 490330 515460 (CertBST.n 490329 425139 CertBST.e CertBST.e) CertBST.e) (CertBST.n 490731 431024 CertBST.e CertBST.e)) (CertBST.n 490941 362703 (CertBST.n 490923 420090 CertBST.e CertBST.e) (CertBST.n 490942 507540 CertBST.e CertBST.e))) (CertBST.n 491178 574761 (CertBST.n 491175 406923 (CertBST.n 491163 411312 (CertBST.n 491115 415701 CertBST.e CertBST.e) CertBST.e) (CertBST.n 491177 285087 CertBST.e CertBST.e)) (CertBST.n 491183 551760 (CertBST.n 491179 3091 CertBST.e CertBST.e) (CertBST.n 491195 556149 CertBST.e CertBST.e)))))) (CertBST.n 501739 429473 (CertBST.n 497367 508662 (CertBST.n 494073 534050 (CertBST.n 491435 564927 (CertBST.n 491389 564971 (CertBST.n 491295 368555 (CertBST.n 491243 560538 CertBST.e CertBST.e) CertBST.e) (CertBST.n 491419 263142 CertBST.e CertBST.e)) (CertBST.n 493942 258566 (CertBST.n 493930 565686 CertBST.e CertBST.e) (CertBST.n 494069 286187 CertBST.e CertBST.e))) (CertBST.n 497257 390588 (CertBST.n 496533 561561 (CertBST.n 496249 570537 (CertBST.n 496217 425700 CertBST.e CertBST.e) CertBST.e) (CertBST.n 497053 390335 CertBST.e CertBST.e)) (CertBST.n 497365 218988 (CertBST.n 497306 568337 CertBST.e CertBST.e) (CertBST.n 497366 363825 CertBST.e CertBST.e)))) (CertBST.n 499305 245751 (CertBST.n 498281 535425 (CertBST.n 498138 237831 (CertBST.n 497899 422378 (CertBST.n 497894 246587 CertBST.e CertBST.e) CertBST.e) (CertBST.n 498170 538472 CertBST.e CertBST.e)) (CertBST.n 498535 547217 (CertBST.n 498358 286110 CertBST.e CertBST.e) (CertBST.n 499035 541959 CertBST.e CertBST.e))) (CertBST.n 500861 555863 (CertBST.n 499573 550704 (CertBST.n 499567 214599 (CertBST.n 499453 404778 CertBST.e CertBST.e) CertBST.e) (CertBST.n 500219 206228 CertBST.e CertBST.e)) (CertBST.n 501595 419925 (CertBST.n 501207 268323 CertBST.e CertBST.e) (CertBST.n 501727 256707 CertBST.e CertBST.e))))) (CertBST.n 503542 559482 (CertBST.n 502650 255387 (CertBST.n 502265 421113 (CertBST.n 502185 547338 (CertBST.n 502167 560516 (CertBST.n 501993 573738 CertBST.e CertBST.e) CertBST.e) (CertBST.n 502199 535128 CertBST.e CertBST.e)) (CertBST.n 502586 277112 (CertBST.n 502521 565950 CertBST.e CertBST.e) (CertBST.n 502633 258907 CertBST.e CertBST.e))) (CertBST.n 503290 363044 (CertBST.n 502777 276276 (CertBST.n 502715 275924 (CertBST.n 502713 412104 CertBST.e CertBST.e) CertBST.e) (CertBST.n 502782 242121 CertBST.e CertBST.e)) (CertBST.n 503465 429792 (CertBST.n 503399 268422 CertBST.e CertBST.e) (CertBST.n 503470 262977 CertBST.e CertBST.e)))) (CertBST.n 505719 241197 (CertBST.n 505065 551694 (CertBST.n 503722 247665 (CertBST.n 503550 417912 (CertBST.n 503546 273075 CertBST.e CertBST.e) CertBST.e) (CertBST.n 504317 533775 CertBST.e CertBST.e)) (CertBST.n 505454 551496 (CertBST.n 505255 520014 CertBST.e CertBST.e) (CertBST.n 505709 250118 CertBST.e CertBST.e))) (CertBST.n 506399 274120 (CertBST.n 506293 566115 (CertBST.n 506238 201828 (CertBST.n 505983 560483 CertBST.e CertBST.e) CertBST.e) (CertBST.n 506301 233442 CertBST.e CertBST.e)) (CertBST.n 506845 360899 (CertBST.n 506586 358314 CertBST.e CertBST.e) (CertBST.n 506875 512292 CertBST.e CertBST.e)))))))
private def certSub30 : CertBST := (CertBST.n 520121 281490 (CertBST.n 515967 376926 (CertBST.n 513903 216843 (CertBST.n 509951 285098 (CertBST.n 507563 267531 (CertBST.n 507321 243243 (CertBST.n 507311 258863 (CertBST.n 507305 529650 CertBST.e CertBST.e) CertBST.e) (CertBST.n 507327 417626 CertBST.e CertBST.e)) (CertBST.n 507758 568128 (CertBST.n 507643 543950 CertBST.e CertBST.e) (CertBST.n 507898 548548 CertBST.e CertBST.e))) (CertBST.n 513399 570075 (CertBST.n 511662 403425 (CertBST.n 511655 574739 (CertBST.n 511643 546117 CertBST.e CertBST.e) CertBST.e) (CertBST.n 512598 561000 CertBST.e CertBST.e)) (CertBST.n 513502 573584 (CertBST.n 513463 280401 CertBST.e CertBST.e) (CertBST.n 513527 425238 CertBST.e CertBST.e)))) (CertBST.n 515695 214698 (CertBST.n 515413 421883 (CertBST.n 514735 561682 (CertBST.n 514023 220385 (CertBST.n 513941 570548 CertBST.e CertBST.e) CertBST.e) (CertBST.n 514927 214665 CertBST.e CertBST.e)) (CertBST.n 515483 268488 (CertBST.n 515439 216876 CertBST.e CertBST.e) (CertBST.n 515545 261041 CertBST.e CertBST.e))) (CertBST.n 515947 372537 (CertBST.n 515935 232089 (CertBST.n 515758 548262 (CertBST.n 515735 238887 CertBST.e CertBST.e) CertBST.e) (CertBST.n 515943 517374 CertBST.e CertBST.e)) (CertBST.n 515950 368148 (CertBST.n 515949 512985 CertBST.e CertBST.e) (CertBST.n 515951 1617 CertBST.e CertBST.e))))) (CertBST.n 519598 539484 (CertBST.n 517869 269676 (CertBST.n 517590 251240 (CertBST.n 516089 573837 (CertBST.n 516079 526152 (CertBST.n 516015 236478 CertBST.e CertBST.e) CertBST.e) (CertBST.n 517525 252318 CertBST.e CertBST.e)) (CertBST.n 517806 399036 (CertBST.n 517591 413160 CertBST.e CertBST.e) (CertBST.n 517867 400103 CertBST.e CertBST.e))) (CertBST.n 518893 411246 (CertBST.n 518830 254199 (CertBST.n 517979 564762 (CertBST.n 517879 275913 CertBST.e CertBST.e) CertBST.e) (CertBST.n 518831 208406 CertBST.e CertBST.e)) (CertBST.n 519097 556941 (CertBST.n 519066 404525 CertBST.e CertBST.e) (CertBST.n 519579 413325 CertBST.e CertBST.e)))) (CertBST.n 519855 425370 (CertBST.n 519846 574596 (CertBST.n 519807 229119 (CertBST.n 519790 535095 (CertBST.n 519638 263901 CertBST.e CertBST.e) CertBST.e) (CertBST.n 519838 530706 CertBST.e CertBST.e)) (CertBST.n 519853 280533 (CertBST.n 519850 429759 CertBST.e CertBST.e) (CertBST.n 519854 1826 CertBST.e CertBST.e))) (CertBST.n 520047 215721 (CertBST.n 519918 245421 (CertBST.n 519917 556083 (CertBST.n 519870 241032 CertBST.e CertBST.e) CertBST.e) (CertBST.n 520030 499202 CertBST.e CertBST.e)) (CertBST.n 520105 567897 (CertBST.n 520089 426327 CertBST.e CertBST.e) (CertBST.n 520110 249810 CertBST.e CertBST.e)))))) (CertBST.n 1402557 389367 (CertBST.n 523759 365255 (CertBST.n 522877 363077 (CertBST.n 521942 559878 (CertBST.n 521686 560967 (CertBST.n 521593 403689 (CertBST.n 521566 233475 CertBST.e CertBST.e) CertBST.e) (CertBST.n 521845 280709 CertBST.e CertBST.e)) (CertBST.n 522683 254364 (CertBST.n 522198 558789 CertBST.e CertBST.e) (CertBST.n 522741 223685 CertBST.e CertBST.e))) (CertBST.n 523257 551727 (CertBST.n 523111 394680 (CertBST.n 523110 249843 (CertBST.n 523109 539517 CertBST.e CertBST.e) CertBST.e) (CertBST.n 523157 563519 CertBST.e CertBST.e)) (CertBST.n 523259 406890 (CertBST.n 523258 265320 CertBST.e CertBST.e) (CertBST.n 523675 554895 CertBST.e CertBST.e)))) (CertBST.n 1399421 389499 (CertBST.n 524269 273031 (CertBST.n 523950 258588 (CertBST.n 523947 557205 (CertBST.n 523870 274263 CertBST.e CertBST.e) CertBST.e) (CertBST.n 524143 216810 CertBST.e CertBST.e)) (CertBST.n 1398425 542861 (CertBST.n 1398249 556281 CertBST.e CertBST.e) (CertBST.n 1398629 276485 CertBST.e CertBST.e))) (CertBST.n 1402293 506418 (CertBST.n 1400218 547371 (CertBST.n 1399737 237897 (CertBST.n 1399673 281886 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1400541 539649 CertBST.e CertBST.e)) (CertBST.n 1402469 280698 (CertBST.n 1402362 416834 CertBST.e CertBST.e) (CertBST.n 1402486 425667 CertBST.e CertBST.e))))) (CertBST.n 1407605 560670 (CertBST.n 1406314 537306 (CertBST.n 1403869 384890 (CertBST.n 1403517 247929 (CertBST.n 1403493 425535 (CertBST.n 1403358 563794 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1403814 281457 CertBST.e CertBST.e)) (CertBST.n 1404517 570372 (CertBST.n 1404381 568920 CertBST.e CertBST.e) (CertBST.n 1404645 538406 CertBST.e CertBST.e))) (CertBST.n 1407338 250899 (CertBST.n 1406878 409167 (CertBST.n 1406589 574629 (CertBST.n 1406454 269852 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1406885 351054 CertBST.e CertBST.e)) (CertBST.n 1407581 565059 (CertBST.n 1407357 287430 CertBST.e CertBST.e) (CertBST.n 1407597 420222 CertBST.e CertBST.e)))) (CertBST.n 1408637 284955 (CertBST.n 1407741 569448 (CertBST.n 1407614 269874 (CertBST.n 1407613 2959 (CertBST.n 1407609 415833 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1407677 283041 CertBST.e CertBST.e)) (CertBST.n 1408362 395736 (CertBST.n 1407869 429000 CertBST.e CertBST.e) (CertBST.n 1408502 218922 CertBST.e CertBST.e))) (CertBST.n 1414869 220011 (CertBST.n 1414637 548427 (CertBST.n 1414569 572132 (CertBST.n 1408766 420860 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1414749 565818 CertBST.e CertBST.e)) (CertBST.n 1415014 417516 (CertBST.n 1414870 364848 CertBST.e CertBST.e) (CertBST.n 1415070 259941 CertBST.e CertBST.e)))))))
private def certSub31 : CertBST := (CertBST.n 1465181 508596 (CertBST.n 1423997 538725 (CertBST.n 1421245 572693 (CertBST.n 1416934 382668 (CertBST.n 1415930 426580 (CertBST.n 1415773 276144 (CertBST.n 1415642 373890 (CertBST.n 1415573 419694 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1415806 564641 CertBST.e CertBST.e)) (CertBST.n 1416793 281864 (CertBST.n 1416121 382734 CertBST.e CertBST.e) (CertBST.n 1416797 420981 CertBST.e CertBST.e))) (CertBST.n 1420765 424083 (CertBST.n 1419193 360888 (CertBST.n 1419166 546348 (CertBST.n 1416941 406703 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1419765 262922 CertBST.e CertBST.e)) (CertBST.n 1421182 285846 (CertBST.n 1420917 543818 CertBST.e CertBST.e) (CertBST.n 1421213 220440 CertBST.e CertBST.e)))) (CertBST.n 1423258 286275 (CertBST.n 1423006 430947 (CertBST.n 1422805 286319 (CertBST.n 1422750 572517 (CertBST.n 1422717 552596 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1422958 415437 CertBST.e CertBST.e)) (CertBST.n 1423198 281721 (CertBST.n 1423029 408914 CertBST.e CertBST.e) (CertBST.n 1423254 431112 CertBST.e CertBST.e))) (CertBST.n 1423326 426558 (CertBST.n 1423278 277332 (CertBST.n 1423262 4114 (CertBST.n 1423261 568293 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1423294 563739 CertBST.e CertBST.e)) (CertBST.n 1423805 284691 (CertBST.n 1423710 262856 CertBST.e CertBST.e) (CertBST.n 1423982 413127 CertBST.e CertBST.e))))) (CertBST.n 1437085 407979 (CertBST.n 1433078 557315 (CertBST.n 1432313 374055 (CertBST.n 1425310 255552 (CertBST.n 1424886 221100 (CertBST.n 1424286 400389 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1432278 282953 CertBST.e CertBST.e)) (CertBST.n 1432505 524304 (CertBST.n 1432485 561616 CertBST.e CertBST.e) (CertBST.n 1433053 278124 CertBST.e CertBST.e))) (CertBST.n 1436149 551892 (CertBST.n 1435254 493680 (CertBST.n 1435101 560142 (CertBST.n 1433574 552816 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1436125 415305 CertBST.e CertBST.e)) (CertBST.n 1437033 378444 (CertBST.n 1436150 407055 CertBST.e CertBST.e) (CertBST.n 1437054 430067 CertBST.e CertBST.e)))) (CertBST.n 1439421 273053 (CertBST.n 1437165 258753 (CertBST.n 1437149 3113 (CertBST.n 1437145 399201 (CertBST.n 1437141 544038 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1437150 249975 CertBST.e CertBST.e)) (CertBST.n 1437594 273845 (CertBST.n 1437405 269346 CertBST.e CertBST.e) (CertBST.n 1437629 421135 CertBST.e CertBST.e))) (CertBST.n 1464798 559218 (CertBST.n 1440474 347798 (CertBST.n 1440381 393888 (CertBST.n 1439646 550737 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1464730 247797 CertBST.e CertBST.e)) (CertBST.n 1465177 363759 (CertBST.n 1464809 543114 CertBST.e CertBST.e) (CertBST.n 1465178 362670 CertBST.e CertBST.e)))))) (CertBST.n 1482454 224829 (CertBST.n 1470110 281798 (CertBST.n 1466010 529815 (CertBST.n 1465758 421905 (CertBST.n 1465753 272679 (CertBST.n 1465750 277068 (CertBST.n 1465182 507507 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1465754 4169 CertBST.e CertBST.e)) (CertBST.n 1465818 430683 (CertBST.n 1465786 567864 CertBST.e CertBST.e) (CertBST.n 1465833 398277 CertBST.e CertBST.e))) (CertBST.n 1468022 570504 (CertBST.n 1466266 384978 (CertBST.n 1466102 210584 (CertBST.n 1466086 378279 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1467881 547503 CertBST.e CertBST.e)) (CertBST.n 1468922 554840 (CertBST.n 1468134 429528 CertBST.e CertBST.e) (CertBST.n 1469850 538593 CertBST.e CertBST.e)))) (CertBST.n 1473134 408738 (CertBST.n 1472230 574365 (CertBST.n 1471977 402666 (CertBST.n 1471973 572594 (CertBST.n 1470389 534347 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1472190 382833 CertBST.e CertBST.e)) (CertBST.n 1472413 272811 (CertBST.n 1472373 396044 CertBST.e CertBST.e) (CertBST.n 1472429 417648 CertBST.e CertBST.e))) (CertBST.n 1481326 260964 (CertBST.n 1480602 247676 (CertBST.n 1480422 524403 (CertBST.n 1473946 393756 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1481178 229053 CertBST.e CertBST.e)) (CertBST.n 1482214 233607 (CertBST.n 1482138 542982 CertBST.e CertBST.e) (CertBST.n 1482342 515625 CertBST.e CertBST.e))))) (CertBST.n 1505902 550308 (CertBST.n 1488798 413556 (CertBST.n 1482682 420200 (CertBST.n 1482478 506847 (CertBST.n 1482470 3740 (CertBST.n 1482469 216051 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1482486 369666 CertBST.e CertBST.e)) (CertBST.n 1488505 277497 (CertBST.n 1488494 398145 CertBST.e CertBST.e) (CertBST.n 1488621 273867 CertBST.e CertBST.e))) (CertBST.n 1498854 519849 (CertBST.n 1498038 413567 (CertBST.n 1498022 421223 (CertBST.n 1497529 560274 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1498745 422334 CertBST.e CertBST.e)) (CertBST.n 1505694 568370 (CertBST.n 1502685 286902 CertBST.e CertBST.e) (CertBST.n 1505758 356499 CertBST.e CertBST.e)))) (CertBST.n 1548006 524238 (CertBST.n 1538653 495891 (CertBST.n 1533597 554697 (CertBST.n 1533558 280830 (CertBST.n 1533541 573309 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1538526 560285 CertBST.e CertBST.e)) (CertBST.n 1546713 352110 (CertBST.n 1538654 206217 CertBST.e CertBST.e) (CertBST.n 1546718 498069 CertBST.e CertBST.e))) (CertBST.n 1677726 530871 (CertBST.n 1554294 390423 (CertBST.n 1554293 535260 (CertBST.n 1554022 223652 CertBST.e CertBST.e) CertBST.e) (CertBST.n 1554334 268719 CertBST.e CertBST.e)) (CertBST.n 1685113 273108 (CertBST.n 1677790 386034 CertBST.e CertBST.e) (CertBST.n 1685406 417945 CertBST.e CertBST.e)))))))

private def certTree : CertBST := (CertBST.n 287958 411675 (CertBST.n 88733 267630 (CertBST.n 28293 254331 (CertBST.n 17209 569910 (CertBST.n 4146 176484 certSub0 certSub1) (CertBST.n 22619 391083 certSub2 certSub3)) (CertBST.n 75191 369303 (CertBST.n 67883 400422 certSub4 certSub5) (CertBST.n 82911 382272 certSub6 certSub7))) (CertBST.n 111322 211365 (CertBST.n 96425 550715 (CertBST.n 91641 237468 certSub8 certSub9) (CertBST.n 104345 529694 certSub10 certSub11)) (CertBST.n 125387 526548 (CertBST.n 118686 552849 certSub12 certSub13) (CertBST.n 281178 543972 certSub14 certSub15)))) (CertBST.n 374453 399828 (CertBST.n 325077 254958 (CertBST.n 306731 428571 (CertBST.n 298861 495858 certSub16 certSub17) (CertBST.n 316634 408540 certSub18 certSub19)) (CertBST.n 354974 382701 (CertBST.n 341150 573254 certSub20 certSub21) (CertBST.n 366279 228756 certSub22 certSub23))) (CertBST.n 452215 400257 (CertBST.n 415701 407682 (CertBST.n 389001 404382 certSub24 certSub25) (CertBST.n 434621 286506 certSub26 certSub27)) (CertBST.n 507289 384813 (CertBST.n 482461 539814 certSub28 certSub29) (CertBST.n 1415518 555753 certSub30 certSub31)))))

private def enc (p0 p1 v1 p2 v2 : ℕ) : ℕ :=
  p0 + 33 * (p1 + 33 * (v1 + 4 * (p2 + 33 * v2)))

private lemma enc_injective {p0 p1 v1 p2 v2 q0 q1 w1 q2 w2 : ℕ}
    (hp0 : p0 < 33) (hp1 : p1 < 33) (hv1 : v1 < 4) (hp2 : p2 < 33) (_hv2 : v2 < 4)
    (hq0 : q0 < 33) (hq1 : q1 < 33) (hw1 : w1 < 4) (hq2 : q2 < 33) (_hw2 : w2 < 4)
    (h : enc p0 p1 v1 p2 v2 = enc q0 q1 w1 q2 w2) :
    p0 = q0 ∧ p1 = q1 ∧ v1 = w1 ∧ p2 = q2 ∧ v2 = w2 := by
  unfold enc at h
  omega

private def checkOne (p0 p1 v1 p2 v2 : ℕ) : Bool :=
  let s := (colSyn p0 1).add ((colSyn p1 v1).add (colSyn p2 v2))
  let s3 := s.sigma.sigma.sigma
  !s.isZero && !s3.beq s && certTree.get s.canon.pack == some (enc p0 p1 v1 p2 v2)

private def allNat (start : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f start && allNat (start + 1) k f

private lemma allNat_spec {start len : ℕ} {f : ℕ → Bool}
    (h : allNat start len f = true) {i : ℕ} (hlo : start ≤ i) (hhi : i < start + len) :
    f i = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [allNat, Bool.and_eq_true] at h
    by_cases heq : i = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private def gaps3 : List (ℕ × ℕ) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,4),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7)]

private def checkW1 : Bool :=
  allNat 0 3 fun b => checkOne (11 * b) 0 0 0 0

private def checkW2a : Bool :=
  allNat 0 3 fun b =>
    allNat 1 5 fun r =>
      allNat 1 3 fun v1 =>
        checkOne (11 * b) (11 * b + r) v1 0 0

private def checkW2b : Bool :=
  allNat 0 3 fun b =>
    allNat (11 * (b + 1)) (33 - 11 * (b + 1)) fun p1 =>
      allNat 1 3 fun v1 =>
        checkOne (11 * b) p1 v1 0 0

private def checkW3a : Bool :=
  allNat 0 3 fun b =>
    gaps3.all fun (r1, r2) =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne (11 * b) (11 * b + r1) v1 (11 * b + r2) v2

private def checkW3b_0 : Bool :=
  allNat 1 5 fun r1 =>
    allNat 11 11 fun p2 =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne 0 r1 v1 p2 v2

private def checkW3b_0b : Bool :=
  allNat 1 5 fun r1 =>
    allNat 22 11 fun p2 =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne 0 r1 v1 p2 v2

private def checkW3b_1 : Bool :=
  allNat 1 5 fun r1 =>
    allNat 22 11 fun p2 =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne 11 (11 + r1) v1 p2 v2

private def checkW3c0_a : Bool :=
  allNat 11 3 fun p1 =>
    allNat (p1 + 1) (32 - p1) fun p2 =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne 0 p1 v1 p2 v2

private def checkW3c0_b : Bool :=
  allNat 14 4 fun p1 =>
    allNat (p1 + 1) (32 - p1) fun p2 =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne 0 p1 v1 p2 v2

private def checkW3c0_c : Bool :=
  allNat 18 4 fun p1 =>
    allNat (p1 + 1) (32 - p1) fun p2 =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne 0 p1 v1 p2 v2

private def checkW3c0_d : Bool :=
  allNat 22 11 fun p1 =>
    allNat (p1 + 1) (32 - p1) fun p2 =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne 0 p1 v1 p2 v2

private def checkW3c1 : Bool :=
  allNat 22 11 fun p1 =>
    allNat (p1 + 1) (32 - p1) fun p2 =>
      allNat 1 3 fun v1 =>
        allNat 1 3 fun v2 =>
          checkOne 11 p1 v1 p2 v2

private theorem cert_w1 : checkW1 = true := rfl
private theorem cert_w2a : checkW2a = true := rfl
private theorem cert_w2b : checkW2b = true := rfl
private theorem cert_w3a : checkW3a = true := rfl
private theorem cert_w3b_0 : checkW3b_0 = true := rfl
private theorem cert_w3b_0b : checkW3b_0b = true := rfl
private theorem cert_w3b_1 : checkW3b_1 = true := rfl
private theorem cert_w3c0_a : checkW3c0_a = true := rfl
private theorem cert_w3c0_b : checkW3c0_b = true := rfl
private theorem cert_w3c0_c : checkW3c0_c = true := rfl
private theorem cert_w3c0_d : checkW3c0_d = true := rfl
private theorem cert_w3c1 : checkW3c1 = true := rfl

/-! ### Part 5: Canonical Orbit Representatives of Weight `1..3` -/

private def IsCanonTuple (p0 p1 v1 p2 v2 : ℕ) : Prop :=
  (∃ b < 3, p0 = 11 * b ∧ p1 = 0 ∧ v1 = 0 ∧ p2 = 0 ∧ v2 = 0) ∨
  (∃ b < 3, ∃ r, 1 ≤ r ∧ r ≤ 5 ∧ 1 ≤ v1 ∧ v1 ≤ 3 ∧
    p0 = 11 * b ∧ p1 = 11 * b + r ∧ p2 = 0 ∧ v2 = 0) ∨
  (∃ b < 3, p0 = 11 * b ∧ 11 * (b + 1) ≤ p1 ∧ p1 < 33 ∧ 1 ≤ v1 ∧ v1 ≤ 3 ∧ p2 = 0 ∧ v2 = 0) ∨
  (∃ b < 3, ∃ r1 r2, (r1, r2) ∈ gaps3 ∧ 1 ≤ v1 ∧ v1 ≤ 3 ∧ 1 ≤ v2 ∧ v2 ≤ 3 ∧
    p0 = 11 * b ∧ p1 = 11 * b + r1 ∧ p2 = 11 * b + r2) ∨
  (∃ b < 3, ∃ r1, 1 ≤ r1 ∧ r1 ≤ 5 ∧ 11 * (b + 1) ≤ p2 ∧ p2 < 33 ∧
    1 ≤ v1 ∧ v1 ≤ 3 ∧ 1 ≤ v2 ∧ v2 ≤ 3 ∧ p0 = 11 * b ∧ p1 = 11 * b + r1) ∨
  (∃ b < 3, p0 = 11 * b ∧ 11 * (b + 1) ≤ p1 ∧ p1 < p2 ∧ p2 < 33 ∧
    1 ≤ v1 ∧ v1 ≤ 3 ∧ 1 ≤ v2 ∧ v2 ≤ 3)

private lemma isCanonTuple_bounds {p0 p1 v1 p2 v2 : ℕ} (h : IsCanonTuple p0 p1 v1 p2 v2) :
    p0 < 33 ∧ p1 < 33 ∧ v1 < 4 ∧ p2 < 33 ∧ v2 < 4 := by
  rcases h with ⟨b, hb, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨b, hb, r, hr1, hr2, hv1, hv2, rfl, rfl, rfl, rfl⟩ |
    ⟨b, hb, rfl, hp1a, hp1b, hv1, hv2, rfl, rfl⟩ |
    ⟨b, hb, r1, r2, hmem, hv1, hv1', hv2, hv2', rfl, rfl, rfl⟩ |
    ⟨b, hb, r1, hr1, hr2, hp2a, hp2b, hv1, hv1', hv2, hv2', rfl, rfl⟩ |
    ⟨b, hb, rfl, hp1a, hp12, hp2b, hv1, hv1', hv2, hv2'⟩
  · omega
  · omega
  · omega
  · have hr : r1 < 11 ∧ r2 < 11 := by
      simp only [gaps3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    omega
  · omega
  · omega

private lemma checkOne_of_isCanon {p0 p1 v1 p2 v2 : ℕ} (h : IsCanonTuple p0 p1 v1 p2 v2) :
    checkOne p0 p1 v1 p2 v2 = true := by
  rcases h with ⟨b, hb, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨b, hb, r, hr1, hr2, hv1, hv2, rfl, rfl, rfl, rfl⟩ |
    ⟨b, hb, rfl, hp1a, hp1b, hv1, hv2, rfl, rfl⟩ |
    ⟨b, hb, r1, r2, hmem, hv1, hv1', hv2, hv2', rfl, rfl, rfl⟩ |
    ⟨b, hb, r1, hr1, hr2, hp2a, hp2b, hv1, hv1', hv2, hv2', rfl, rfl⟩ |
    ⟨b, hb, rfl, hp1a, hp12, hp2b, hv1, hv1', hv2, hv2'⟩
  · exact allNat_spec cert_w1 (by omega) (by omega)
  · have h1 := allNat_spec cert_w2a (i := b) (by omega) (by omega)
    have h2 := allNat_spec h1 (i := r) (by omega) (by omega)
    exact allNat_spec h2 (i := v1) (by omega) (by omega)
  · have h1 := allNat_spec cert_w2b (i := b) (by omega) (by omega)
    have h2 := allNat_spec h1 (i := p1) (by omega) (by omega)
    exact allNat_spec h2 (i := v1) (by omega) (by omega)
  · have h1 := allNat_spec cert_w3a (i := b) (by omega) (by omega)
    have h2 := (List.all_eq_true.mp h1) (r1, r2) hmem
    have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
    exact allNat_spec h3 (i := v2) (by omega) (by omega)
  · interval_cases b
    · by_cases hp2 : p2 < 22
      · have h1 := allNat_spec cert_w3b_0 (i := r1) (by omega) (by omega)
        have h2 := allNat_spec h1 (i := p2) (by omega) (by omega)
        have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
        simpa using allNat_spec h3 (i := v2) (by omega) (by omega)
      · have h1 := allNat_spec cert_w3b_0b (i := r1) (by omega) (by omega)
        have h2 := allNat_spec h1 (i := p2) (by omega) (by omega)
        have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
        simpa using allNat_spec h3 (i := v2) (by omega) (by omega)
    · have h1 := allNat_spec cert_w3b_1 (i := r1) (by omega) (by omega)
      have h2 := allNat_spec h1 (i := p2) (by omega) (by omega)
      have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
      simpa using allNat_spec h3 (i := v2) (by omega) (by omega)
    · omega
  · interval_cases b
    · by_cases h14 : p1 < 14
      · have h1 := allNat_spec cert_w3c0_a (i := p1) (by omega) (by omega)
        have h2 := allNat_spec h1 (i := p2) (by omega) (by omega)
        have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
        simpa using allNat_spec h3 (i := v2) (by omega) (by omega)
      · by_cases h18 : p1 < 18
        · have h1 := allNat_spec cert_w3c0_b (i := p1) (by omega) (by omega)
          have h2 := allNat_spec h1 (i := p2) (by omega) (by omega)
          have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
          simpa using allNat_spec h3 (i := v2) (by omega) (by omega)
        · by_cases h22 : p1 < 22
          · have h1 := allNat_spec cert_w3c0_c (i := p1) (by omega) (by omega)
            have h2 := allNat_spec h1 (i := p2) (by omega) (by omega)
            have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
            simpa using allNat_spec h3 (i := v2) (by omega) (by omega)
          · have h1 := allNat_spec cert_w3c0_d (i := p1) (by omega) (by omega)
            have h2 := allNat_spec h1 (i := p2) (by omega) (by omega)
            have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
            simpa using allNat_spec h3 (i := v2) (by omega) (by omega)
    · have h1 := allNat_spec cert_w3c1 (i := p1) (by omega) (by omega)
      have h2 := allNat_spec h1 (i := p2) (by omega) (by omega)
      have h3 := allNat_spec h2 (i := v1) (by omega) (by omega)
      simpa using allNat_spec h3 (i := v2) (by omega) (by omega)
    · omega

private def sparseVec (p0 p1 v1 p2 v2 : ℕ) : Fin 33 → GF4 :=
  fun j =>
    (if j.val = p0 then GF4.one else 0) +
    ((if j.val = p1 then GF4.fromNat v1 else 0) +
     (if j.val = p2 then GF4.fromNat v2 else 0))

private lemma toSyn_synVec_sparseVec {p0 p1 v1 p2 v2 : ℕ}
    (hp0 : p0 < 33) (hp1 : p1 < 33) (hv1 : v1 < 4) (hp2 : p2 < 33) (hv2 : v2 < 4) :
    toSyn (synVec (sparseVec p0 p1 v1 p2 v2)) =
      (colSyn p0 1).add ((colSyn p1 v1).add (colSyn p2 v2)) := by
  have hsp : sparseVec p0 p1 v1 p2 v2 =
      fun j => single ⟨p0, hp0⟩ GF4.one j +
        (single ⟨p1, hp1⟩ (GF4.fromNat v1) j + single ⟨p2, hp2⟩ (GF4.fromNat v2) j) := by
    funext j; simp [sparseVec, single, Fin.ext_iff]
  rw [hsp, toSyn_synVec_add, toSyn_synVec_add]
  rw [toSyn_synVec_single, toSyn_synVec_single, toSyn_synVec_single]
  rw [GF4.toNat_fromNat_of_lt hv1, GF4.toNat_fromNat_of_lt hv2]
  rfl

private lemma gaps3_bounds {r1 r2 : ℕ} (h : (r1, r2) ∈ gaps3) : 1 ≤ r1 ∧ r1 < r2 ∧ r2 < 11 := by
  simp only [gaps3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma gaps3_mem_of_lex_min {g0 g1 g2 : ℕ}
    (hg0 : 1 ≤ g0) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2) (hsum : g0 + g1 + g2 = 11)
    (h1 : g0 < g1 ∨ (g0 = g1 ∧ g1 < g2))
    (h2 : g0 < g2 ∨ (g0 = g2 ∧ g1 < g0)) :
    (g0, g0 + g1) ∈ gaps3 := by
  have hg0_le : g0 ≤ 9 := by omega
  have hg1_le : g1 ≤ 9 := by omega
  interval_cases g0 <;> interval_cases g1 <;> simp [gaps3] at * <;> omega

private lemma exists_lex_min_triple {g0 g1 g2 : ℕ}
    (hg0 : 1 ≤ g0) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2) (hsum : g0 + g1 + g2 = 11) :
    ((g0 < g1 ∨ (g0 = g1 ∧ g1 < g2)) ∧ (g0 < g2 ∨ (g0 = g2 ∧ g1 < g0))) ∨
    ((g1 < g2 ∨ (g1 = g2 ∧ g2 < g0)) ∧ (g1 < g0 ∨ (g1 = g0 ∧ g2 < g1))) ∨
    ((g2 < g0 ∨ (g2 = g0 ∧ g0 < g1)) ∧ (g2 < g1 ∨ (g2 = g1 ∧ g0 < g2))) := by
  omega

set_option maxHeartbeats 400000 in
/-- Every nonzero `GF(4)^33` vector `u` of Hamming weight `1 ≤ wt(u) ≤ 3` lies in the
`⟨tau⟩`-orbit of a canonical sparse representative `sparseVec p0 p1 v1 p2 v2`. -/
private lemma exists_canon_rep (u : Fin 33 → GF4) (hpos : 1 ≤ hammingWeight u)
    (hle : hammingWeight u ≤ 3) :
    ∃ k < 33, ∃ p0 p1 v1 p2 v2 : ℕ,
      IsCanonTuple p0 p1 v1 p2 v2 ∧ tau^[k] u = sparseVec p0 p1 v1 p2 v2 := by
  -- Helper: given a vector w with w(11*b) ≠ 0, scale by tau^[11*m] so (tau^[11*m] w)(11*b) = 1
  have scale_at : ∀ (w : Fin 33 → GF4) (b : ℕ) (hb : b < 3),
      w ⟨11 * b, by omega⟩ ≠ 0 →
      ∃ m < 3, (tau^[11 * m] w) ⟨11 * b, by omega⟩ = GF4.one ∧
        ∀ j : Fin 33, (tau^[11 * m] w) j ≠ 0 ↔ w j ≠ 0 := by
    intro w b hb hne
    obtain ⟨m, hm, h1⟩ := GF4.w2_pow_scale_one hne
    refine ⟨m, hm, ?_, ?_⟩
    · interval_cases m
      · simpa using h1
      · simpa [tau_eleven] using h1
      · have h22 : (11 * 2 : ℕ) = 11 + 11 := rfl
        rw [h22, Function.iterate_add_apply, tau_eleven, tau_eleven]
        simpa using h1
    · intro j
      interval_cases m
      · simp
      · simp only [mul_one, tau_eleven]
        constructor
        · intro h hw; exact h (by rw [hw, GF4.mul_zero])
        · exact GF4.w2_mul_ne_zero
      · have h22 : (11 * 2 : ℕ) = 11 + 11 := rfl
        rw [h22, Function.iterate_add_apply, tau_eleven, tau_eleven]
        constructor
        · intro h hw; exact h (by rw [hw, GF4.mul_zero, GF4.mul_zero])
        · intro hw; exact GF4.w2_mul_ne_zero (GF4.w2_mul_ne_zero hw)
  -- Helper: shift by k < 11 and scale by 11*m so total shift < 33
  have shift_and_scale : ∀ (r : ℕ) (hr : r < 11) (b : ℕ) (hb : b < 3),
      u ⟨11 * b + r, by omega⟩ ≠ 0 →
      ∃ k < 33, let w := tau^[k] u
        w ⟨11 * b, by omega⟩ = GF4.one ∧
        ∀ c : Fin 33, w c ≠ 0 ↔
          u ⟨11 * (c.val / 11) + (c.val % 11 + r) % 11, by omega⟩ ≠ 0 := by
    intro r hr b hb hne
    let k0 := (11 - r) % 11
    have hk0 : k0 < 11 := Nat.mod_lt _ (by omega)
    have hshift : ∀ c : Fin 33, (tau^[k0] u) c ≠ 0 ↔
        u ⟨11 * (c.val / 11) + (c.val % 11 + r) % 11, by omega⟩ ≠ 0 := by
      intro c
      have h := tau_preserves_block_support u k0 ⟨c.val / 11, by omega⟩
        ⟨(c.val % 11 + r) % 11, by omega⟩
      have hpos : (⟨11 * (c.val / 11) + ((c.val % 11 + r) % 11 + k0) % 11, by omega⟩ : Fin 33) = c := by
        ext; dsimp [k0]; omega
      rw [hpos] at h
      exact h
    have hne0 : (tau^[k0] u) ⟨11 * b, by omega⟩ ≠ 0 := by
      rw [hshift ⟨11 * b, by omega⟩]
      have heq : (⟨11 * ((11 * b) / 11) + ((11 * b) % 11 + r) % 11, by omega⟩ : Fin 33) =
          ⟨11 * b + r, by omega⟩ := by ext; dsimp; omega
      rw [heq]; exact hne
    obtain ⟨m, hm, h1, hsupp⟩ := scale_at (tau^[k0] u) b hb hne0
    refine ⟨11 * m + k0, by omega, ?_, ?_⟩
    · rw [Function.iterate_add_apply]; exact h1
    · intro c
      rw [Function.iterate_add_apply, hsupp c, hshift c]
  -- Support of u
  set S : Finset (Fin 33) := Finset.univ.filter fun j => u j ≠ 0 with hS_def
  have hScard_pos : 1 ≤ S.card := hpos
  have hScard_le : S.card ≤ 3 := hle
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  -- Minimum block index b among j ∈ S
  set Bset : Finset ℕ := S.image (fun j : Fin 33 => j.val / 11)
  have hBne : Bset.Nonempty := hSne.image _
  set b : ℕ := Bset.min' hBne
  have hb_mem : b ∈ Bset := Finset.min'_mem Bset hBne
  have hb_lt : b < 3 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb_mem
    omega
  have hb_min : ∀ j ∈ S, b ≤ j.val / 11 := by
    intro j hj
    exact Finset.min'_le Bset (j.val / 11) (Finset.mem_image_of_mem _ hj)
  -- Block-b subset of S
  set Sb : Finset (Fin 33) := S.filter (fun j => j.val / 11 = b)
  have hSb_ne : Sb.Nonempty := by
    obtain ⟨j, hjS, hjb⟩ := Finset.mem_image.mp hb_mem
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjb⟩⟩
  have hSb_sub : Sb ⊆ S := Finset.filter_subset _ _
  have hSb_card_pos : 1 ≤ Sb.card := Finset.card_pos.mpr hSb_ne
  have hSb_card_le : Sb.card ≤ 3 := le_trans (Finset.card_le_card hSb_sub) hScard_le
  -- Helper: given w with support T, extract sparseVec representation
  have eq_sparse1 : ∀ (w : Fin 33 → GF4) (p0 : ℕ) (hp0 : p0 < 33),
      w ⟨p0, hp0⟩ = GF4.one → (∀ j : Fin 33, j.val ≠ p0 → w j = 0) →
      w = sparseVec p0 0 0 0 0 := by
    intro w p0 hp0 h0 hrest
    have h0z : GF4.fromNat 0 = (0 : GF4) := rfl
    funext j
    unfold sparseVec
    simp only [h0z, ite_self, add_zero]
    by_cases hj : j.val = p0
    · have : j = ⟨p0, hp0⟩ := Fin.ext hj
      subst this; simp [h0]
    · simp [hj, hrest j hj]
  have eq_sparse2 : ∀ (w : Fin 33 → GF4) (p0 p1 : ℕ) (hp0 : p0 < 33) (hp1 : p1 < 33),
      p0 ≠ p1 → w ⟨p0, hp0⟩ = GF4.one →
      (∀ j : Fin 33, j.val ≠ p0 → j.val ≠ p1 → w j = 0) →
      w = sparseVec p0 p1 (w ⟨p1, hp1⟩).toNat 0 0 := by
    intro w p0 p1 hp0 hp1 hne h0 hrest
    have h0z : GF4.fromNat 0 = (0 : GF4) := rfl
    funext j
    unfold sparseVec
    simp only [h0z, ite_self, add_zero]
    by_cases hj0 : j.val = p0
    · have : j = ⟨p0, hp0⟩ := Fin.ext hj0
      subst this; simp [hne, h0]
    · by_cases hj1 : j.val = p1
      · have : j = ⟨p1, hp1⟩ := Fin.ext hj1
        subst this; simp [hj0, GF4.fromNat_toNat]
      · simp [hj0, hj1, hrest j hj0 hj1]
  have eq_sparse3 : ∀ (w : Fin 33 → GF4) (p0 p1 p2 : ℕ)
      (hp0 : p0 < 33) (hp1 : p1 < 33) (hp2 : p2 < 33),
      p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 → w ⟨p0, hp0⟩ = GF4.one →
      (∀ j : Fin 33, j.val ≠ p0 → j.val ≠ p1 → j.val ≠ p2 → w j = 0) →
      w = sparseVec p0 p1 (w ⟨p1, hp1⟩).toNat p2 (w ⟨p2, hp2⟩).toNat := by
    intro w p0 p1 p2 hp0 hp1 hp2 h01 h02 h12 h0 hrest
    funext j
    unfold sparseVec
    by_cases hj0 : j.val = p0
    · have : j = ⟨p0, hp0⟩ := Fin.ext hj0
      subst this; simp [h01, h02, h0]
    · by_cases hj1 : j.val = p1
      · have : j = ⟨p1, hp1⟩ := Fin.ext hj1
        subst this; simp [hj0, h12, GF4.fromNat_toNat]
      · by_cases hj2 : j.val = p2
        · have : j = ⟨p2, hp2⟩ := Fin.ext hj2
          subst this; simp [hj0, hj1, GF4.fromNat_toNat]
        · simp [hj0, hj1, hj2, hrest j hj0 hj1 hj2]
  -- Case split on Sb.card ∈ {1, 2, 3}
  have hSb_cases : Sb.card = 1 ∨ Sb.card = 2 ∨ Sb.card = 3 := by omega
  rcases hSb_cases with hSb1 | hSb2 | hSb3
  · -- Case Sb.card = 1
    obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp hSb1
    have hj0_mem : j0 ∈ Sb := by rw [hj0_eq]; exact Finset.mem_singleton_self j0
    have hj0_S : j0 ∈ S := (Finset.mem_filter.mp hj0_mem).1
    have hj0_b : j0.val / 11 = b := (Finset.mem_filter.mp hj0_mem).2
    have hj0_ne : u ⟨11 * b + j0.val % 11, by omega⟩ ≠ 0 := by
      have heq : (⟨11 * b + j0.val % 11, by omega⟩ : Fin 33) = j0 := by ext; dsimp; omega
      rw [heq]; exact (Finset.mem_filter.mp hj0_S).2
    obtain ⟨k, hk, h1, hsupp⟩ := shift_and_scale (j0.val % 11) (by omega) b hb_lt hj0_ne
    set w := tau^[k] u
    set T : Finset (Fin 33) := Finset.univ.filter fun j => w j ≠ 0
    have hTcard : T.card = S.card := tau_preserves_weight u k
    have hT_ge : ∀ j ∈ T, 11 * b ≤ j.val := by
      intro j hj
      have hj' := (hsupp j).mp (Finset.mem_filter.mp hj).2
      have hjS : (⟨11 * (j.val / 11) + (j.val % 11 + j0.val % 11) % 11, by omega⟩ : Fin 33) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
      have hmin := hb_min _ hjS
      dsimp at hmin; omega
    have hT_block_b : ∀ j ∈ T, j.val / 11 = b → j.val = 11 * b := by
      intro j hj hjb
      have hj' := (hsupp j).mp (Finset.mem_filter.mp hj).2
      let pre : Fin 33 := ⟨11 * (j.val / 11) + (j.val % 11 + j0.val % 11) % 11, by omega⟩
      have hpre_Sb : pre ∈ Sb := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, ?_⟩
        dsimp [pre]; omega
      rw [hj0_eq, Finset.mem_singleton] at hpre_Sb
      have hval := congrArg Fin.val hpre_Sb
      dsimp [pre] at hval; omega
    have hT0 : (⟨11 * b, by omega⟩ : Fin 33) ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1]; decide⟩
    set Trest := T.erase ⟨11 * b, by omega⟩
    have hTrest_gt : ∀ j ∈ Trest, 11 * (b + 1) ≤ j.val := by
      intro j hj
      obtain ⟨hne, hjT⟩ := Finset.mem_erase.mp hj
      have hge := hT_ge j hjT
      have hnb : j.val / 11 ≠ b := fun hjb => hne (Fin.ext (hT_block_b j hjT hjb))
      omega
    have hTrest_card : Trest.card = S.card - 1 := by
      rw [Finset.card_erase_of_mem hT0, hTcard]
    have hScard_cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hScard_cases with hS1 | hS2 | hS3
    · -- Weight 1: W1
      have hTrest0 : Trest = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨k, hk, 11 * b, 0, 0, 0, 0, Or.inl ⟨b, hb_lt, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      apply eq_sparse1 w (11 * b) (by omega) h1
      intro j hne
      by_contra hwj
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
      have hjR : j ∈ Trest := Finset.mem_erase.mpr ⟨fun h => hne (congrArg Fin.val h), hjT⟩
      rw [hTrest0] at hjR; exact Finset.notMem_empty j hjR
    · -- Weight 2: W2b
      obtain ⟨j1, hj1_eq⟩ := Finset.card_eq_one.mp (by omega : Trest.card = 1)
      have hj1_mem : j1 ∈ Trest := by rw [hj1_eq]; exact Finset.mem_singleton_self j1
      have hj1_ge : 11 * (b + 1) ≤ j1.val := hTrest_gt j1 hj1_mem
      have hj1_ne : w j1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj1_mem)).2
      have hv1_pos : 1 ≤ (w j1).toNat := by
        cases h : w j1 with
        | zero => exact absurd h hj1_ne
        | one => decide
        | w => decide
        | w2 => decide
      have hv1_le : (w j1).toNat ≤ 3 := by have := (w j1).toNat_lt_four; omega
      refine ⟨k, hk, 11 * b, j1.val, (w j1).toNat, 0, 0,
        Or.inr (Or.inr (Or.inl ⟨b, hb_lt, rfl, hj1_ge, j1.isLt, hv1_pos, hv1_le, rfl, rfl⟩)), ?_⟩
      apply eq_sparse2 w (11 * b) j1.val (by omega) j1.isLt (by omega) h1
      intro j hne0 hne1
      by_contra hwj
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
      have hjR : j ∈ Trest := Finset.mem_erase.mpr ⟨fun h => hne0 (congrArg Fin.val h), hjT⟩
      rw [hj1_eq, Finset.mem_singleton] at hjR
      exact hne1 (congrArg Fin.val hjR)
    · -- Weight 3: W3c
      obtain ⟨j1, j2, hj12, hTrest_eq⟩ := Finset.card_eq_two.mp (by omega : Trest.card = 2)
      -- Order j1, j2 so p1 < p2
      have hj12_val : j1.val ≠ j2.val := fun h => hj12 (Fin.ext h)
      let a1 := if j1.val < j2.val then j1 else j2
      let a2 := if j1.val < j2.val then j2 else j1
      have ha12 : a1.val < a2.val := by dsimp [a1, a2]; split_ifs <;> omega
      have hTrest_eq' : Trest = {a1, a2} := by
        dsimp [a1, a2]; split_ifs
        · exact hTrest_eq
        · rw [hTrest_eq, Finset.pair_comm]
      have ha1_mem : a1 ∈ Trest := by rw [hTrest_eq']; simp
      have ha2_mem : a2 ∈ Trest := by rw [hTrest_eq']; simp
      have ha1_ge : 11 * (b + 1) ≤ a1.val := hTrest_gt a1 ha1_mem
      have ha1_ne : w a1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1_mem)).2
      have ha2_ne : w a2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2_mem)).2
      have hv1_pos : 1 ≤ (w a1).toNat := GF4.toNat_pos_of_ne_zero ha1_ne
      have hv1_le : (w a1).toNat ≤ 3 := by have := (w a1).toNat_lt_four; omega
      have hv2_pos : 1 ≤ (w a2).toNat := GF4.toNat_pos_of_ne_zero ha2_ne
      have hv2_le : (w a2).toNat ≤ 3 := by have := (w a2).toNat_lt_four; omega
      refine ⟨k, hk, 11 * b, a1.val, (w a1).toNat, a2.val, (w a2).toNat,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb_lt, rfl, ha1_ge, ha12, a2.isLt,
          hv1_pos, hv1_le, hv2_pos, hv2_le⟩)))), ?_⟩
      apply eq_sparse3 w (11 * b) a1.val a2.val (by omega) a1.isLt a2.isLt
        (by omega) (by omega) (by omega) h1
      intro j hne0 hne1 hne2
      by_contra hwj
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
      have hjR : j ∈ Trest := Finset.mem_erase.mpr ⟨fun h => hne0 (congrArg Fin.val h), hjT⟩
      rw [hTrest_eq', Finset.mem_insert, Finset.mem_singleton] at hjR
      rcases hjR with rfl | rfl
      · exact hne1 rfl
      · exact hne2 rfl
  · -- Case Sb.card = 2
    obtain ⟨j1, j2, hj12, hSb_eq⟩ := Finset.card_eq_two.mp hSb2
    have hj1_mem : j1 ∈ Sb := by rw [hSb_eq]; simp
    have hj2_mem : j2 ∈ Sb := by rw [hSb_eq]; simp
    have hj1_b : j1.val / 11 = b := (Finset.mem_filter.mp hj1_mem).2
    have hj2_b : j2.val / 11 = b := (Finset.mem_filter.mp hj2_mem).2
    have hj1_S : j1 ∈ S := (Finset.mem_filter.mp hj1_mem).1
    have hj2_S : j2 ∈ S := (Finset.mem_filter.mp hj2_mem).1
    -- Pick which of j1, j2 to shift to 0 so the other lands in 1..5
    have hdiff : (j2.val % 11 + 11 - j1.val % 11) % 11 ≤ 5 ∨
        (j1.val % 11 + 11 - j2.val % 11) % 11 ≤ 5 := by
      have : j1.val % 11 ≠ j2.val % 11 := fun h => hj12 (Fin.ext (by omega))
      omega
    -- Uniformly choose (x0, x1) = (j1, j2) or (j2, j1) so gap r1 ∈ 1..5
    have hpair : ∃ x0 x1 : Fin 33, Sb = {x0, x1} ∧ x0 ∈ S ∧ x1 ∈ S ∧
        x0.val / 11 = b ∧ x1.val / 11 = b ∧
        1 ≤ (x1.val % 11 + 11 - x0.val % 11) % 11 ∧
        (x1.val % 11 + 11 - x0.val % 11) % 11 ≤ 5 := by
      have hne_mod : j1.val % 11 ≠ j2.val % 11 := fun h => hj12 (Fin.ext (by omega))
      rcases hdiff with h | h
      · exact ⟨j1, j2, hSb_eq, hj1_S, hj2_S, hj1_b, hj2_b, by omega, h⟩
      · exact ⟨j2, j1, by rw [hSb_eq, Finset.pair_comm], hj2_S, hj1_S, hj2_b, hj1_b, by omega, h⟩
    obtain ⟨x0, x1, hSb_eq', hx0_S, hx1_S, hx0_b, hx1_b, hr1_lo, hr1_hi⟩ := hpair
    set r1 := (x1.val % 11 + 11 - x0.val % 11) % 11
    have hx0_ne : u ⟨11 * b + x0.val % 11, by omega⟩ ≠ 0 := by
      have heq : (⟨11 * b + x0.val % 11, by omega⟩ : Fin 33) = x0 := by ext; dsimp; omega
      rw [heq]; exact (Finset.mem_filter.mp hx0_S).2
    obtain ⟨k, hk, h1, hsupp⟩ := shift_and_scale (x0.val % 11) (by omega) b hb_lt hx0_ne
    set w := tau^[k] u
    set T : Finset (Fin 33) := Finset.univ.filter fun j => w j ≠ 0
    have hTcard : T.card = S.card := tau_preserves_weight u k
    have hT_ge : ∀ j ∈ T, 11 * b ≤ j.val := by
      intro j hj
      have hj' := (hsupp j).mp (Finset.mem_filter.mp hj).2
      have hjS : (⟨11 * (j.val / 11) + (j.val % 11 + x0.val % 11) % 11, by omega⟩ : Fin 33) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
      have hmin := hb_min _ hjS
      dsimp at hmin; omega
    have hT_block_b : ∀ j ∈ T, j.val / 11 = b → j.val = 11 * b ∨ j.val = 11 * b + r1 := by
      intro j hj hjb
      have hj' := (hsupp j).mp (Finset.mem_filter.mp hj).2
      let pre : Fin 33 := ⟨11 * (j.val / 11) + (j.val % 11 + x0.val % 11) % 11, by omega⟩
      have hpre_Sb : pre ∈ Sb := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, ?_⟩
        dsimp [pre]; omega
      rw [hSb_eq', Finset.mem_insert, Finset.mem_singleton] at hpre_Sb
      rcases hpre_Sb with h | h
      · left; have hv := congrArg Fin.val h; dsimp [pre] at hv; omega
      · right; have hv := congrArg Fin.val h; dsimp [pre] at hv; omega
    have hT0 : (⟨11 * b, by omega⟩ : Fin 33) ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1]; decide⟩
    have hT1_ne : w ⟨11 * b + r1, by omega⟩ ≠ 0 := by
      rw [hsupp ⟨11 * b + r1, by omega⟩]
      have heq : (⟨11 * ((11 * b + r1) / 11) + ((11 * b + r1) % 11 + x0.val % 11) % 11, by omega⟩ : Fin 33) = x1 := by
        ext; dsimp [r1]; omega
      rw [heq]; exact (Finset.mem_filter.mp hx1_S).2
    have hT1 : (⟨11 * b + r1, by omega⟩ : Fin 33) ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT1_ne⟩
    have hv1_pos : 1 ≤ (w ⟨11 * b + r1, by omega⟩).toNat := GF4.toNat_pos_of_ne_zero hT1_ne
    have hv1_le : (w ⟨11 * b + r1, by omega⟩).toNat ≤ 3 := by
      have := (w ⟨11 * b + r1, by omega⟩).toNat_lt_four; omega
    set Trest := (T.erase ⟨11 * b, by omega⟩).erase ⟨11 * b + r1, by omega⟩
    have hT1_in_erase : (⟨11 * b + r1, by omega⟩ : Fin 33) ∈ T.erase ⟨11 * b, by omega⟩ :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hT1⟩
    have hTrest_card : Trest.card = S.card - 2 := by
      rw [Finset.card_erase_of_mem hT1_in_erase, Finset.card_erase_of_mem hT0, hTcard]
      omega
    have hTrest_gt : ∀ j ∈ Trest, 11 * (b + 1) ≤ j.val := by
      intro j hj
      obtain ⟨hne1, hj'⟩ := Finset.mem_erase.mp hj
      obtain ⟨hne0, hjT⟩ := Finset.mem_erase.mp hj'
      have hge := hT_ge j hjT
      have hnb : j.val / 11 ≠ b := fun hjb => by
        rcases hT_block_b j hjT hjb with h | h
        · exact hne0 (Fin.ext h)
        · exact hne1 (Fin.ext h)
      omega
    have hS_ge2 : 2 ≤ S.card := by
      have := Finset.card_le_card hSb_sub; omega
    have hScard_cases : S.card = 2 ∨ S.card = 3 := by omega
    rcases hScard_cases with hS2 | hS3
    · -- Weight 2: W2a
      have hTrest0 : Trest = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨k, hk, 11 * b, 11 * b + r1, (w ⟨11 * b + r1, by omega⟩).toNat, 0, 0,
        Or.inr (Or.inl ⟨b, hb_lt, r1, hr1_lo, hr1_hi, hv1_pos, hv1_le, rfl, rfl, rfl, rfl⟩), ?_⟩
      apply eq_sparse2 w (11 * b) (11 * b + r1) (by omega) (by omega) (by omega) h1
      intro j hne0 hne1
      by_contra hwj
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
      have hjR : j ∈ Trest := Finset.mem_erase.mpr ⟨fun h => hne1 (congrArg Fin.val h),
        Finset.mem_erase.mpr ⟨fun h => hne0 (congrArg Fin.val h), hjT⟩⟩
      rw [hTrest0] at hjR; exact Finset.notMem_empty j hjR
    · -- Weight 3: W3b
      obtain ⟨j2, hj2_eq⟩ := Finset.card_eq_one.mp (by omega : Trest.card = 1)
      have hj2_mem : j2 ∈ Trest := by rw [hj2_eq]; exact Finset.mem_singleton_self j2
      have hj2_ge : 11 * (b + 1) ≤ j2.val := hTrest_gt j2 hj2_mem
      have hj2_ne : w j2 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj2_mem))).2
      have hv2_pos : 1 ≤ (w j2).toNat := GF4.toNat_pos_of_ne_zero hj2_ne
      have hv2_le : (w j2).toNat ≤ 3 := by have := (w j2).toNat_lt_four; omega
      refine ⟨k, hk, 11 * b, 11 * b + r1, (w ⟨11 * b + r1, by omega⟩).toNat,
        j2.val, (w j2).toNat,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb_lt, r1, hr1_lo, hr1_hi, hj2_ge, j2.isLt,
          hv1_pos, hv1_le, hv2_pos, hv2_le, rfl, rfl⟩)))), ?_⟩
      apply eq_sparse3 w (11 * b) (11 * b + r1) j2.val (by omega) (by omega) j2.isLt
        (by omega) (by omega) (by omega) h1
      intro j hne0 hne1 hne2
      by_contra hwj
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
      have hjR : j ∈ Trest := Finset.mem_erase.mpr ⟨fun h => hne1 (congrArg Fin.val h),
        Finset.mem_erase.mpr ⟨fun h => hne0 (congrArg Fin.val h), hjT⟩⟩
      rw [hj2_eq, Finset.mem_singleton] at hjR
      exact hne2 (congrArg Fin.val hjR)
  · -- Case Sb.card = 3 (so Sb = S, all 3 entries in block b)
    have hSb_eq_S : Sb = S := Finset.eq_of_subset_of_card_le hSb_sub (by omega)
    obtain ⟨a, c, d, hac, had, hcd, hSb_eq⟩ := Finset.card_eq_three.mp hSb3
    -- Sort {a, c, d} into x0 < x1 < x2
    have hsort : ∃ x0 x1 x2 : Fin 33, Sb = {x0, x1, x2} ∧ x0.val < x1.val ∧ x1.val < x2.val := by
      have h1 : a.val ≠ c.val := fun h => hac (Fin.ext h)
      have h2 : a.val ≠ d.val := fun h => had (Fin.ext h)
      have h3 : c.val ≠ d.val := fun h => hcd (Fin.ext h)
      by_cases hlt1 : a.val < c.val
      · by_cases hlt2 : c.val < d.val
        · exact ⟨a, c, d, hSb_eq, hlt1, hlt2⟩
        · by_cases hlt3 : a.val < d.val
          · exact ⟨a, d, c, by rw [hSb_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hlt3, by omega⟩
          · exact ⟨d, a, c, by rw [hSb_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, by omega, hlt1⟩
      · by_cases hlt2 : a.val < d.val
        · exact ⟨c, a, d, by rw [hSb_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, by omega, hlt2⟩
        · by_cases hlt3 : c.val < d.val
          · exact ⟨c, d, a, by rw [hSb_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hlt3, by omega⟩
          · exact ⟨d, c, a, by rw [hSb_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, by omega, by omega⟩
    obtain ⟨x0, x1, x2, hSb_eq', hx01, hx12⟩ := hsort
    have hx0_mem : x0 ∈ Sb := by rw [hSb_eq']; simp
    have hx1_mem : x1 ∈ Sb := by rw [hSb_eq']; simp
    have hx2_mem : x2 ∈ Sb := by rw [hSb_eq']; simp
    have hx0_b : x0.val / 11 = b := (Finset.mem_filter.mp hx0_mem).2
    have hx1_b : x1.val / 11 = b := (Finset.mem_filter.mp hx1_mem).2
    have hx2_b : x2.val / 11 = b := (Finset.mem_filter.mp hx2_mem).2
    have hx0_S : x0 ∈ S := (Finset.mem_filter.mp hx0_mem).1
    have hx1_S : x1 ∈ S := (Finset.mem_filter.mp hx1_mem).1
    have hx2_S : x2 ∈ S := (Finset.mem_filter.mp hx2_mem).1
    let g0 := x1.val % 11 - x0.val % 11
    let g1 := x2.val % 11 - x1.val % 11
    let g2 := 11 - (x2.val % 11 - x0.val % 11)
    have hg0 : 1 ≤ g0 := by dsimp [g0]; omega
    have hg1 : 1 ≤ g1 := by dsimp [g1]; omega
    have hg2 : 1 ≤ g2 := by dsimp [g2]; omega
    have hgsum : g0 + g1 + g2 = 11 := by dsimp [g0, g1, g2]; omega
    -- Choose cyclic rotation (y0, y1, y2) with lex-min gaps (d0, d1, d2)
    have hrot : ∃ y0 y1 y2 : Fin 33, Sb = {y0, y1, y2} ∧ y0 ∈ S ∧ y1 ∈ S ∧ y2 ∈ S ∧
        y0.val / 11 = b ∧ y1.val / 11 = b ∧ y2.val / 11 = b ∧
        ((y1.val % 11 + 11 - y0.val % 11) % 11,
         (y2.val % 11 + 11 - y0.val % 11) % 11) ∈ gaps3 := by
      rcases exists_lex_min_triple hg0 hg1 hg2 hgsum with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨x0, x1, x2, hSb_eq', hx0_S, hx1_S, hx2_S, hx0_b, hx1_b, hx2_b, ?_⟩
        have hm := gaps3_mem_of_lex_min hg0 hg1 hg2 hgsum h1 h2
        have hp : ((x1.val % 11 + 11 - x0.val % 11) % 11, (x2.val % 11 + 11 - x0.val % 11) % 11) = (g0, g0 + g1) :=
          Prod.ext (by dsimp [g0]; omega) (by dsimp [g0, g1]; omega)
        rw [hp]; exact hm
      · refine ⟨x1, x2, x0, by rw [hSb_eq']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
          hx1_S, hx2_S, hx0_S, hx1_b, hx2_b, hx0_b, ?_⟩
        have hm := gaps3_mem_of_lex_min hg1 hg2 hg0 (by omega) h1 h2
        have hp : ((x2.val % 11 + 11 - x1.val % 11) % 11, (x0.val % 11 + 11 - x1.val % 11) % 11) = (g1, g1 + g2) :=
          Prod.ext (by dsimp [g1]; omega) (by dsimp [g1, g2]; omega)
        rw [hp]; exact hm
      · refine ⟨x2, x0, x1, by rw [hSb_eq']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
          hx2_S, hx0_S, hx1_S, hx2_b, hx0_b, hx1_b, ?_⟩
        have hm := gaps3_mem_of_lex_min hg2 hg0 hg1 (by omega) h1 h2
        have hp : ((x0.val % 11 + 11 - x2.val % 11) % 11, (x1.val % 11 + 11 - x2.val % 11) % 11) = (g2, g2 + g0) :=
          Prod.ext (by dsimp [g2]; omega) (by dsimp [g2, g0]; omega)
        rw [hp]; exact hm
    obtain ⟨y0, y1, y2, hSb_eq'', hy0_S, hy1_S, hy2_S, hy0_b, hy1_b, hy2_b, hgap_mem⟩ := hrot
    set r1 := (y1.val % 11 + 11 - y0.val % 11) % 11
    set r2 := (y2.val % 11 + 11 - y0.val % 11) % 11
    have hr_bounds : 1 ≤ r1 ∧ r1 < r2 ∧ r2 < 11 := gaps3_bounds hgap_mem
    have hy0_ne : u ⟨11 * b + y0.val % 11, by omega⟩ ≠ 0 := by
      have heq : (⟨11 * b + y0.val % 11, by omega⟩ : Fin 33) = y0 := by ext; dsimp; omega
      rw [heq]; exact (Finset.mem_filter.mp hy0_S).2
    obtain ⟨k, hk, h1, hsupp⟩ := shift_and_scale (y0.val % 11) (by omega) b hb_lt hy0_ne
    set w := tau^[k] u
    have hw1_ne : w ⟨11 * b + r1, by omega⟩ ≠ 0 := by
      rw [hsupp ⟨11 * b + r1, by omega⟩]
      have heq : (⟨11 * ((11 * b + r1) / 11) + ((11 * b + r1) % 11 + y0.val % 11) % 11, by omega⟩ : Fin 33) = y1 := by
        ext; dsimp [r1]; omega
      rw [heq]; exact (Finset.mem_filter.mp hy1_S).2
    have hw2_ne : w ⟨11 * b + r2, by omega⟩ ≠ 0 := by
      rw [hsupp ⟨11 * b + r2, by omega⟩]
      have heq : (⟨11 * ((11 * b + r2) / 11) + ((11 * b + r2) % 11 + y0.val % 11) % 11, by omega⟩ : Fin 33) = y2 := by
        ext; dsimp [r2]; omega
      rw [heq]; exact (Finset.mem_filter.mp hy2_S).2
    have hv1_pos : 1 ≤ (w ⟨11 * b + r1, by omega⟩).toNat := GF4.toNat_pos_of_ne_zero hw1_ne
    have hv1_le : (w ⟨11 * b + r1, by omega⟩).toNat ≤ 3 := by
      have := (w ⟨11 * b + r1, by omega⟩).toNat_lt_four; omega
    have hv2_pos : 1 ≤ (w ⟨11 * b + r2, by omega⟩).toNat := GF4.toNat_pos_of_ne_zero hw2_ne
    have hv2_le : (w ⟨11 * b + r2, by omega⟩).toNat ≤ 3 := by
      have := (w ⟨11 * b + r2, by omega⟩).toNat_lt_four; omega
    refine ⟨k, hk, 11 * b, 11 * b + r1, (w ⟨11 * b + r1, by omega⟩).toNat,
      11 * b + r2, (w ⟨11 * b + r2, by omega⟩).toNat,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb_lt, r1, r2, hgap_mem,
        hv1_pos, hv1_le, hv2_pos, hv2_le, rfl, rfl, rfl⟩))), ?_⟩
    apply eq_sparse3 w (11 * b) (11 * b + r1) (11 * b + r2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1
    intro j hne0 hne1 hne2
    by_contra hwj
    have hj' := (hsupp j).mp hwj
    let pre : Fin 33 := ⟨11 * (j.val / 11) + (j.val % 11 + y0.val % 11) % 11, by omega⟩
    have hpre_S : pre ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
    rw [← hSb_eq_S, hSb_eq'', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpre_S
    rcases hpre_S with h | h | h
    · have hv := congrArg Fin.val h; dsimp [pre] at hv; exact hne0 (by omega)
    · have hv := congrArg Fin.val h; dsimp [pre] at hv; exact hne1 (by omega)
    · have hv := congrArg Fin.val h; dsimp [pre] at hv; exact hne2 (by omega)

/-! ### Part 6: Support Splitting and Exact Minimum Distance `d = 7` -/

private lemma split_weight_le_six (v : Fin 33 → GF4) (hv : v ≠ 0) (hw : hammingWeight v ≤ 6) :
    ∃ a b : Fin 33 → GF4,
      (∀ j : Fin 33, v j = a j + b j) ∧
      (∀ j : Fin 33, ¬ (a j ≠ 0 ∧ b j ≠ 0)) ∧
      1 ≤ hammingWeight a ∧ hammingWeight a ≤ 3 ∧ hammingWeight b ≤ 3 := by
  set S : Finset (Fin 33) := Finset.univ.filter fun j => v j ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv
    funext j
    by_contra hj
    have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hemp] at this
    exact Finset.notMem_empty j this
  set L : List (Fin 33) := S.toList
  have hLlen : L.length = S.card := Finset.length_toList S
  have hLnodup : L.Nodup := Finset.nodup_toList S
  set L1 := L.take 3
  set L2 := L.drop 3
  set S1 : Finset (Fin 33) := L1.toFinset
  set S2 : Finset (Fin 33) := L2.toFinset
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [List.mem_toFinset] at hx1 hx2
    have hnd : (L1 ++ L2).Nodup := by simpa [L1, L2] using hLnodup
    exact (List.nodup_append.mp hnd).2.2 x hx1 x hx2 rfl
  have hunion : ∀ j : Fin 33, j ∈ S ↔ j ∈ S1 ∨ j ∈ S2 := by
    intro j
    rw [← Finset.mem_toList (s := S)]
    have hL : L = L1 ++ L2 := (List.take_append_drop 3 L).symm
    rw [show S.toList = L from rfl, hL, List.mem_append, List.mem_toFinset, List.mem_toFinset]
  let a : Fin 33 → GF4 := fun j => if j ∈ S1 then v j else 0
  let b : Fin 33 → GF4 := fun j => if j ∈ S2 then v j else 0
  have ha_supp : (Finset.univ.filter fun j => a j ≠ 0) = S1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
    by_cases hj : j ∈ S1
    · simp only [hj, ↓reduceIte, iff_true]
      have hjS : j ∈ S := (hunion j).mpr (Or.inl hj)
      exact (Finset.mem_filter.mp hjS).2
    · simp [hj]
  have hb_supp : (Finset.univ.filter fun j => b j ≠ 0) = S2 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]
    by_cases hj : j ∈ S2
    · simp only [hj, ↓reduceIte, iff_true]
      have hjS : j ∈ S := (hunion j).mpr (Or.inr hj)
      exact (Finset.mem_filter.mp hjS).2
    · simp [hj]
  have hS1_card : S1.card = L1.length := List.toFinset_card_of_nodup (hLnodup.take)
  have hS2_card : S2.card = L2.length := List.toFinset_card_of_nodup (hLnodup.drop)
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp [a, b]
    by_cases hj1 : j ∈ S1
    · have hj2 : j ∉ S2 := Finset.disjoint_left.mp hdisj hj1
      simp [hj1, hj2]
    · by_cases hj2 : j ∈ S2
      · simp [hj1, hj2]
      · have hjS : j ∉ S := fun h => by rcases (hunion j).mp h with h1 | h2 <;> contradiction
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, S] at hjS
        simp [hj1, hj2, hjS]
  · intro j ⟨ha, hb⟩
    dsimp [a, b] at ha hb
    split_ifs at ha hb with h1 h2
    · exact Finset.disjoint_left.mp hdisj h1 h2
    · exact hb rfl
    · exact ha rfl
    · exact ha rfl
  · rw [hammingWeight, ha_supp, hS1_card]; dsimp [L1]; rw [List.length_take]; omega
  · rw [hammingWeight, ha_supp, hS1_card]; dsimp [L1]; rw [List.length_take]; omega
  · have hSw : S.card = hammingWeight v := rfl
    rw [hammingWeight, hb_supp, hS2_card]; dsimp [L2]; rw [List.length_drop]; omega

/-- Theorem 3: Exact dual minimum distance lower bound `d(C^⊥_H) ≥ 7` (also certifying purity). -/
public theorem dual_min_distance_ge_seven :
    ∀ v : Fin 33 → GF4, InHermitianDual v → v ≠ 0 → 7 ≤ hammingWeight v := by
  intro v hdual hv
  by_contra hlt
  push Not at hlt
  have hw6 : hammingWeight v ≤ 6 := by omega
  obtain ⟨a, b, hv_eq, hdisj, ha_pos, ha_le, hb_le⟩ := split_weight_le_six v hv hw6
  -- From v ∈ C^⊥_H and v = a + b, we get synVec a = synVec b (characteristic 2)
  have hsyn_eq : synVec a = synVec b := by
    funext i
    have h0 : synVec v i = 0 := hdual i
    have hv' : v = fun j => a j + b j := funext hv_eq
    rw [hv', synVec_add] at h0
    exact (GF4.add_eq_zero_iff _ _).mp h0
  -- Put `a` into canonical orbit representative
  obtain ⟨ka, hka, p0, p1, v1, p2, v2, hca, hta⟩ := exists_canon_rep a ha_pos ha_le
  have hba := isCanonTuple_bounds hca
  have hchk_a := checkOne_of_isCanon hca
  unfold checkOne at hchk_a
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk_a
  obtain ⟨⟨hsa_nz_b, hsa_s3_b⟩, htree_a⟩ := hchk_a
  set sa : Syn := (colSyn p0 1).add ((colSyn p1 v1).add (colSyn p2 v2))
  have hsa_eq : toSyn (synVec (tau^[ka] a)) = sa := by
    rw [hta]
    exact toSyn_synVec_sparseVec hba.1 hba.2.1 hba.2.2.1 hba.2.2.2.1 hba.2.2.2.2
  have hsa_nz : sa ≠ Syn.zero := by
    intro h0
    have : sa.isZero = true := (Syn.isZero_iff sa).mpr h0
    rw [this] at hsa_nz_b; contradiction
  have hsa_s3 : sa.sigma.sigma.sigma ≠ sa := by
    intro h3
    have : sa.sigma.sigma.sigma.beq sa = true := (Syn.beq_iff _ _).mpr h3
    rw [this] at hsa_s3_b; contradiction
  -- Therefore b ≠ 0 (else synVec a = synVec b = 0, contradicting sa ≠ 0)
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, synVec_zero] at hsyn_eq
    have h0 : toSyn (synVec (tau^[ka] a)) = Syn.zero := by
      rw [toSyn_synVec_iterate_tau, hsyn_eq]
      have hz : toSyn (0 : Fin 11 → GF4) = Syn.zero := rfl
      rw [hz]
      exact Syn.sigma_iterate_zero ka
    rw [hsa_eq] at h0
    exact hsa_nz h0
  have hb_pos : 1 ≤ hammingWeight b := by
    unfold hammingWeight
    refine Finset.card_pos.mpr ?_
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hb_ne
    funext j
    by_contra hj
    have : j ∈ Finset.univ.filter fun j => b j ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hemp] at this; exact Finset.notMem_empty j this
  -- Put `b` into canonical orbit representative
  obtain ⟨kb, hkb, q0, q1, w1, q2, w2, hcb, htb⟩ := exists_canon_rep b hb_pos hb_le
  have hbb := isCanonTuple_bounds hcb
  have hchk_b := checkOne_of_isCanon hcb
  unfold checkOne at hchk_b
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk_b
  obtain ⟨_, htree_b⟩ := hchk_b
  set sb : Syn := (colSyn q0 1).add ((colSyn q1 w1).add (colSyn q2 w2))
  have hsb_eq : toSyn (synVec (tau^[kb] b)) = sb := by
    rw [htb]
    exact toSyn_synVec_sparseVec hbb.1 hbb.2.1 hbb.2.2.1 hbb.2.2.2.1 hbb.2.2.2.2
  -- Since synVec a = synVec b, their canonical syndromes are equal!
  have hcanon_eq : sa.canon = sb.canon := by
    rw [← hsa_eq, ← hsb_eq, toSyn_synVec_iterate_tau, toSyn_synVec_iterate_tau,
        Syn.canon_iterate_sigma, Syn.canon_iterate_sigma, hsyn_eq]
  -- BST lookup gives enc equality, hence identical canonical tuple!
  have henc_eq : enc p0 p1 v1 p2 v2 = enc q0 q1 w1 q2 w2 := by
    have h1 := htree_a
    rw [hcanon_eq, htree_b] at h1
    exact Option.some.inj h1.symm
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    enc_injective hba.1 hba.2.1 hba.2.2.1 hba.2.2.2.1 hba.2.2.2.2
      hbb.1 hbb.2.1 hbb.2.2.1 hbb.2.2.2.1 hbb.2.2.2.2 henc_eq
  -- Hence tau^[ka] a = tau^[kb] b
  have htab : tau^[ka] a = tau^[kb] b := by rw [hta, htb]
  -- Set m = (ka + 33 - kb) % 33 < 33 so b = tau^[m] a
  set m := (ka + (33 - kb)) % 33
  have hm_lt : m < 33 := Nat.mod_lt _ (by omega)
  have hb_eq_tau : b = tau^[m] a := by
    have h1 : tau^[33 - kb] (tau^[kb] b) = b := by
      rw [← Function.iterate_add_apply, show (33 - kb) + kb = 33 by omega, tau_thirtythree]
    rw [← htab, ← Function.iterate_add_apply] at h1
    have hmod : ∀ n : ℕ, tau^[n] a = tau^[n % 33] a := by
      intro n
      have hdiv : n = (n / 33) * 33 + n % 33 := by rw [mul_comm]; exact (Nat.div_add_mod n 33).symm
      conv_lhs => rw [hdiv, Function.iterate_add_apply]
      have h33k : ∀ t : ℕ, tau^[t * 33] (tau^[n % 33] a) = tau^[n % 33] a := by
        intro t; induction t with
        | zero => simp
        | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, tau_thirtythree, ih]
      exact h33k (n / 33)
    rw [hmod] at h1
    have hadd : (33 - kb + ka) % 33 = m := by dsimp [m]; omega
    rw [hadd] at h1
    exact h1.symm
  -- If m = 0 then b = a, contradicting disjoint supports of a and b
  by_cases hm0 : m = 0
  · rw [hm0] at hb_eq_tau
    simp only [Function.iterate_zero, id_eq] at hb_eq_tau
    have ha_ne : a ≠ 0 := by rw [← hb_eq_tau]; exact hb_ne
    have : ∃ j : Fin 33, a j ≠ 0 := by
      by_contra hall; push Not at hall; exact ha_ne (funext hall)
    obtain ⟨j, hj⟩ := this
    exact hdisj j ⟨hj, by rw [hb_eq_tau]; exact hj⟩
  -- Otherwise 1 ≤ m < 33, so sa is fixed by sigma^[m] and hence by sigma^[gcd m 33]
  · have hsa_fix_m : Syn.sigma^[m] sa = sa := by
      rw [← hsa_eq, toSyn_synVec_iterate_tau, ← Function.iterate_add_apply, add_comm,
          Function.iterate_add_apply, ← toSyn_synVec_iterate_tau, ← hb_eq_tau,
          ← hsyn_eq, ← toSyn_synVec_iterate_tau]
    have hg := Syn.iterate_sigma_gcd hsa_fix_m
    have hdvd : Nat.gcd m 33 ∣ 33 := Nat.gcd_dvd_right m 33
    have hpos_g : 0 < Nat.gcd m 33 := Nat.gcd_pos_of_pos_right m (by omega)
    have hlt_g : Nat.gcd m 33 < 33 := by
      have hle_m : Nat.gcd m 33 ≤ m := Nat.gcd_le_left 33 (by omega)
      omega
    -- Proper positive divisors of 33 are 1, 3, 11
    have hg_cases : Nat.gcd m 33 = 1 ∨ Nat.gcd m 33 = 3 ∨ Nat.gcd m 33 = 11 := by
      obtain ⟨q, hq⟩ := hdvd
      have hq_ge : 2 ≤ q := by nlinarith
      have hq_le : q ≤ 33 := by nlinarith
      interval_cases q <;> omega
    rcases hg_cases with h1 | h3 | h11
    · rw [h1, Function.iterate_one] at hg
      apply hsa_s3
      rw [hg, hg, hg]
    · rw [h3] at hg
      exact hsa_s3 hg
    · rw [h11, Syn.sigma_eleven] at hg
      exact hsa_nz (Syn.scaleW_eq_self_imp_zero hg)

/-- Theorem 4: Exact logical minimum distance lower bound `∀ v ∈ C^⊥_H \ C, wt(v) ≥ 7`. -/
public theorem logical_min_distance_ge_seven :
    ∀ v : Fin 33 → GF4, InHermitianDual v → ¬ InStabilizerCode v → 7 ≤ hammingWeight v := by
  intro v hdual hnotC
  apply dual_min_distance_ge_seven v hdual
  intro hv0
  apply hnotC
  refine ⟨0, fun j => ?_⟩
  rw [hv0]
  simp [GF4.zero_mul]

/-- Theorem 6: Combined certification of the pure `[[33, 11, 7]]_2` quantum stabilizer code. -/
public theorem quantum_code_33_11_7_parameters :
    (∀ i j : Fin 11, hermitianInner (H i) (H j) = 0) ∧
    (∀ c : Fin 11 → GF4, (∀ j : Fin 33, ∑ i : Fin 11, c i * H i j = 0) → ∀ i : Fin 11, c i = 0) ∧
    (∀ v : Fin 33 → GF4, InHermitianDual v → v ≠ 0 → 7 ≤ hammingWeight v) ∧
    (∀ v : Fin 33 → GF4, InHermitianDual v → ¬ InStabilizerCode v → 7 ≤ hammingWeight v) ∧
    (InHermitianDual witness ∧ ¬ InStabilizerCode witness ∧ hammingWeight witness = 7) :=
  ⟨hermitian_self_orthogonal, stabilizer_full_rank, dual_min_distance_ge_seven,
   logical_min_distance_ge_seven, witness_exact_distance_seven⟩

end QEC33_11_7
