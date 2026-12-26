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

/-- With no infinite progression there are arbitrarily large scales at which
the number of occurrences up to the scale is bounded above linearly. -/
theorem sparse_scale (pos : ∀ i, 0 < f i) (no : ¬ Progression f) (M : ℕ) :
    ∃ N ≥ M, ∀ V : Finset ℕ, (∀ i ∈ V, f i ≤ N) → V.card < 512 * N := by
  by_contra! high
  apply no
  have h : ∃ n, ∀ t ≥ n, ∃ U : Finset ℕ, 512 * t ≤ U.card ∧ ∀ i ∈ U, f i ≤ t := by
    refine ⟨M, fun t ht => ?_⟩
    obtain ⟨U, small, size⟩ := high t ht
    exact ⟨U, size, small⟩
  obtain ⟨a, e, _, he, sums⟩ := Folkman.linear_threshold f pos h
  exact ⟨a, e, he, sums⟩

/-- A nontrivial segment in a separated family has large step. -/
theorem large_step {V : Finset ℕ}
    (sep : Separated f A (2 * C)) (inside : ∀ i ∈ V, i ∈ A)
    (seg : Folkman.Segment f V b d L) (hd : 0 < d) (hL : 0 < L) :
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
    (seg : Folkman.Segment f V b d L)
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


/-- After excluding all low values and all previously used indices,
enough distinct indices remain for the prefix argument. -/
theorem supply {V : Finset ℕ} (hK : 0 < K)
    (sparse : ∀ S : Finset ℕ, (∀ i ∈ S, f i ≤ N) → S.card < 512 * N)
    (abundant : ∃ S : Finset ℕ, (∀ i ∈ S, i ∈ A) ∧
      K * (1025 * B + 1) * L ≤ K * S.card ∧
      ∀ i ∈ S, f i ≤ K * (1025 * B + 1) * L)
    (scale : N ≤ B * L) (count : V.card ≤ 512 * N + L) :
    ∃ T : Finset ℕ, Disjoint V T ∧ N ≤ T.card ∧
      ∀ i ∈ T, i ∈ A ∧ N < f i ∧ f i ≤ K * (1025 * B + 1) * L := by
  obtain ⟨S, hS, card, small⟩ := abundant
  rw [Nat.mul_assoc K] at card
  have enough := Nat.le_of_mul_le_mul_left card hK
  rw [Nat.add_mul, Nat.mul_assoc, one_mul] at enough
  let P := S.filter (fun i => f i ≤ N)
  have low := sparse P (fun _ hi => (mem_filter.mp hi).2)
  refine ⟨(S \ P) \ V, disjoint_sdiff, ?_, ?_⟩
  · have drop₁ := le_card_sdiff P S
    have drop₂ := le_card_sdiff V (S \ P)
    omega
  · intro i hi
    obtain ⟨hs, hn⟩ := mem_sdiff.mp (mem_sdiff.mp hi).1
    exact ⟨hS _ hs, lt_of_not_ge (fun le => hn (mem_filter.mpr ⟨hs, le⟩)), small _ hs⟩

end SmallDensity

