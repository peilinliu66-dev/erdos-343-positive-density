import Common

namespace SmallDensity
open Finset

/-- Match unequal values in intervals of width T until no further pair is possible.
The sum a takes the lower endpoint of each pair. Any subset of the differences
can then be added by switching just those pairs to their upper endpoints. -/
theorem make_pairs (f : ℕ → ℕ) (S : Finset ℕ) (T : ℕ) (ht : 0 < T) :
    ∃ (R : Finset ℕ) (m : ℕ) (g : ℕ → ℕ) (a : ℕ),
      R ⊆ S ∧ S.card = R.card + 2 * m ∧
      (∀ i ∈ R, ∀ j ∈ R, f i / T = f j / T → f i = f j) ∧
      (∀ i ∈ range m, 0 < g i ∧ g i ≤ T) ∧
      ∀ U ⊆ range m, ∃ V ⊆ S, ∑ i ∈ V, f i = a + ∑ i ∈ U, g i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases done : ∀ i ∈ S, ∀ j ∈ S, f i / T = f j / T → f i = f j
    · refine ⟨S, 0, fun _ => 0, 0, Subset.refl _, by simp, done, by simp, ?_⟩
      intro U hU
      exact ⟨∅, empty_subset _, by simp⟩
    push Not at done
    obtain ⟨x, hx, y, hy, same, diff⟩ := done
    have pick : ∃ i ∈ S, ∃ j ∈ S, f i / T = f j / T ∧ f i < f j := by
      rcases diff.lt_or_gt with h | h
      · exact ⟨x, hx, y, hy, same, h⟩
      · exact ⟨y, hy, x, hx, same.symm, h⟩
    obtain ⟨i, hi, j, hj, hbin, hij⟩ := pick
    have hji : j ∈ S.erase i :=
      mem_erase.mpr ⟨fun h => hij.ne (congrArg f h.symm), hj⟩
    let S' := (S.erase i).erase j
    have sub : S' ⊂ S := Finset.ssubset_of_ssubset_of_subset (erase_ssubset hji) (erase_subset i S)
    obtain ⟨R, m, g, a, hR, hc, hsep, hg, lift⟩ := ih S' sub
    let g' (k : ℕ) := if k = m then f j - f i else g k
    have at_m : g' m = f j - f i := ite_eq_left rfl
    have below (k : ℕ) (hk : k ∈ range m) : g' k = g k := ite_eq_right (mem_range.mp hk).ne
    refine ⟨R, m + 1, g', a + f i, hR.trans sub.1, ?_, hsep, ?_, ?_⟩
    · have eq : S'.card + 1 = (S.erase i).card := card_erase_add_one hji
      have := card_erase_add_one hi
      omega
    · intro k hk
      by_cases h : k = m
      · rw [h, at_m]
        have hlo := Nat.div_mul_le_self (f i) T
        have hhi := Nat.div_add_mod' (f j) T
        rw [hbin] at hlo
        have := Nat.mod_lt (f j) ht
        omega
      · have hk' := mem_range.mpr (show k < m from
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hk)) h)
        rw [below k hk']
        exact hg k hk'
    · intro U hU
      have hr : U.erase m ⊆ range m := by
        intro k hk
        obtain ⟨hne, hmem⟩ := mem_erase.mp hk
        exact mem_range.mpr (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp (hU hmem))) hne)
      obtain ⟨V, hV, eq⟩ := lift _ hr
      have small : V ⊆ S := hV.trans sub.1
      have ee : ∑ k ∈ U.erase m, g' k = ∑ k ∈ U.erase m, g k :=
        sum_congr rfl fun k hk => below k (hr hk)
      by_cases hm : m ∈ U
      · have fresh : j ∉ V := fun h => notMem_erase j _ (hV h)
        refine ⟨insert j V, insert_subset_iff.mpr ⟨hj, small⟩, ?_⟩
        rw [sum_insert fresh, eq, ← sum_erase_add U g' hm, at_m, ee]
        omega
      · have fresh : i ∉ V := fun h => notMem_erase i _ (erase_subset j _ (hV h))
        refine ⟨insert i V, insert_subset_iff.mpr ⟨hi, small⟩, ?_⟩
        rw [erase_eq_of_notMem hm] at ee eq
        rw [sum_insert fresh, eq, ee]
        omega

end SmallDensity

