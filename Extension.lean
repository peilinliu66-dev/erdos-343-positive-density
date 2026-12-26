import Common
import Block

/-!
In a separated family of subset sums, a short block whose sum is nearly
a multiple of the step necessarily gives an exact multiple. The same start
and step are retained at every extension.
-/

namespace SmallDensity
open Finset

variable {f : ℕ → ℕ} {A : Set ℕ} {b d L C N K B : ℕ}

/-- A nontrivial segment in a separated family has large step. -/
theorem large_step {V : Finset ℕ}
    (sep : Separated f A (2 * C)) (inside : ∀ i ∈ V, i ∈ A)
    (seg : Segment f V b d L) (hd : 0 < d) (hL : 0 < L) :
    2 * C < d := by
  obtain ⟨U, hu, h₀⟩ := seg 0 (Nat.zero_le _)
  obtain ⟨W, hw, h₁⟩ := seg 1 hL
  simp only [zero_mul, add_zero, one_mul] at h₀ h₁
  by_contra! small
  have eq := sep U W (fun i hi => inside i (hu hi)) (fun i hi => inside i (hw hi))
    (by omega) (by omega)
  omega


/-- Compare a representation of b, translated by the new block, with one
of b + qd in the old segment. -/
theorem lock_block {V U : Finset ℕ} {q : ℕ}
    (sep : Separated f A (2 * C)) (inside : ∀ i ∈ V, i ∈ A)
    (seg : Segment f V b d L)
    (free : Disjoint V U) (fresh : ∀ i ∈ U, i ∈ A)
    (hq : q ≤ L) (upper : (∑ i ∈ U, f i) ≤ q * d + 2 * C)
    (lower : q * d ≤ (∑ i ∈ U, f i) + 2 * C) :
    (∑ i ∈ U, f i) = q * d := by
  obtain ⟨X, hx, xsum⟩ := seg 0 (Nat.zero_le _)
  obtain ⟨Y, hy, ysum⟩ := seg q hq
  have xusum : (∑ i ∈ X ∪ U, f i) = b + ∑ i ∈ U, f i := by
    rw [sum_union (Disjoint.mono_left hx free), xsum, zero_mul, add_zero]
  have sub : ∀ i ∈ X ∪ U, i ∈ A := by
    intro i hi
    exact (mem_union.mp hi).elim (fun h => inside i (hx h)) (fresh i)
  have eq := sep (X ∪ U) Y sub (fun i hi => inside i (hy hi)) (by omega) (by omega)
  omega

/-- Each new term is at least the common difference. The gain in length
therefore pays for every index consumed by the block. -/
theorem pay_block {U : Finset ℕ} {q : ℕ} (hd : 0 < d)
    (high : ∀ i ∈ U, d ≤ f i) (weight : (∑ i ∈ U, f i) = q * d) :
    U.card ≤ q := by
  have h := card_nsmul_le_sum U f d high
  rw [smul_eq_mul, weight] at h
  exact Nat.le_of_mul_le_mul_right h hd


end SmallDensity
