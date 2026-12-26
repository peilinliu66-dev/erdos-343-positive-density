import Erdos343

/-!
# Labelled corollaries

These derive both statements used in the first draft, for an arbitrary type of
labels. The proofs use the differencing induction and the full density theorem.
The main result in Erdos343.lean does not import this file.
-/

namespace Erdos343
open Finset

/-- The band result is the N = 8n case of the finite induction.
Even the lower bound on the values can be weakened to positivity. -/
theorem finite_block {ι : Type*} {f : ι → ℕ} {S : Finset ι} {n : ℕ}
    (hn : 0 < n) (band : ∀ i ∈ S, n ≤ f i ∧ f i < 2 * n)
    (size : 256 * n ≤ S.card) :
    ∃ b d : ℕ, 0 < d ∧ d ≤ 2 * n ∧ SmallDensity.Segment f S b d (8 * n) := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  let e := S.equivFin.symm
  let a (i : ℕ) : ι := if h : i < S.card then (e ⟨i, h⟩).val else x
  have inside (i : ℕ) : a i ∈ S := by
    unfold a
    split
    · exact Subtype.property _
    · exact hx
  have inj : Set.InjOn a (↑(range S.card) : Set ℕ) := by
    intro i hi j hj eq
    have h₁ : i < S.card := mem_range.mp hi
    have h₂ : j < S.card := mem_range.mp hj
    simp only [a, dite_eq_left h₁, dite_eq_left h₂] at eq
    exact congrArg Fin.val (e.injective (Subtype.ext eq))
  obtain ⟨b, d, hd, small, _, seg⟩ :=
    SmallDensity.denseFinite (fun i => f (a i)) (range S.card) (8 * n) (2 * n)
      (by omega) (fun i _ => by have := band (a i) (inside i); omega)
      (fun i _ => (band (a i) (inside i)).2.le) (by rw [card_range]; omega)
  refine ⟨b, d, hd, small, fun k hk => ?_⟩
  obtain ⟨U, sub, sum⟩ := seg k hk
  refine ⟨U.image a, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact inside j
  · rw [sum_image (inj.mono (show (U : Set ℕ) ⊆ ↑(range S.card) from sub))]
    exact sum

/-- A positive-density multiset with labels of any type contains an infinite
progression starting at a strictly positive sum. -/
theorem indexed_density {ι : Type*} (f : ι → ℕ) (pos : ∀ i, 0 < f i)
    (c : ℝ) (hc : 0 < c)
    (dense : ∃ N : ℕ, ∀ t ≥ N, ∃ U : Finset ι,
      c * (t : ℝ) ≤ (U.card : ℝ) ∧ ∀ i ∈ U, f i ≤ t) :
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ∀ k : ℕ, ∃ U : Finset ι,
      ∑ i ∈ U, f i = b + k * d := by
  classical
  let K : ℕ := ⌈1 / c⌉₊
  have hk : 0 < K := Nat.ceil_pos.mpr (one_div_pos.mpr hc)
  have lower : 1 ≤ (K : ℝ) * c := (div_le_iff₀ hc).mp (Nat.le_ceil (1 / c))
  have useK : SmallDensity.DenseIn f Set.univ K := by
    obtain ⟨N, h⟩ := dense
    refine ⟨N, fun t ht => ?_⟩
    obtain ⟨T, card, values⟩ := h t ht
    refine ⟨T, fun _ _ => Set.mem_univ _, ?_, values⟩
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    calc
      (t : ℝ) ≤ ((K : ℝ) * c) * t := le_mul_of_one_le_left (Nat.cast_nonneg _) lower
      _ = (K : ℝ) * (c * t) := mul_assoc _ _ _
      _ ≤ (K : ℝ) * T.card := mul_le_mul_of_nonneg_left card (Nat.cast_nonneg _)
  obtain ⟨M, a, inj, bound⟩ := SmallDensity.choose_occurrences f K hk useK
  have growth (i : ℕ) : f (a i) ≤ (M + K) * (i + 1) := by
    rw [Nat.add_mul]
    exact (bound i).trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right M (by omega)) _)
  obtain ⟨b, d, hd, segment⟩ :=
    folkman_linear (fun i => f (a i)) (fun i => pos (a i)) ((M + K : ℕ) : ℝ)
      (by exact_mod_cast (show 0 < M + K by omega))
      ⟨0, fun i _ => by exact_mod_cast growth i⟩
  refine ⟨b + d, d, by omega, hd, fun k => ?_⟩
  obtain ⟨U, sum⟩ := segment (k + 1)
  refine ⟨U.image a, ?_⟩
  rw [sum_image inj.injOn, sum, Nat.succ_mul]
  omega

/-- The fixed coefficient 512 follows immediately. -/
theorem linear_threshold {ι : Type*} (f : ι → ℕ) (pos : ∀ i, 0 < f i)
    (dense : ∃ N : ℕ, ∀ t ≥ N, ∃ U : Finset ι,
      512 * t ≤ U.card ∧ ∀ i ∈ U, f i ≤ t) :
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ∀ k : ℕ, ∃ U : Finset ι,
      ∑ i ∈ U, f i = b + k * d := by
  obtain ⟨N, h⟩ := dense
  apply indexed_density f pos 512 (by norm_num)
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨U, card, vals⟩ := h t ht
  exact ⟨U, by exact_mod_cast card, vals⟩

end Erdos343
