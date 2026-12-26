import Common

namespace SmallDensity
open Finset

/-- Two prefix sums out of ⌊d / w⌋ + 2 have residues in the same interval
of width w. We need both endpoints, including the empty prefix. -/
private lemma close_prefixes (P : ℕ → ℕ) {d w : ℕ} (hd : 0 < d) :
    ∃ a b : ℕ, a < b ∧ b ≤ d / w + 1 ∧ P a % d / w = P b % d / w := by
  let bin (k : ℕ) := P k % d / w
  let m := d / w + 1
  have maps : Set.MapsTo bin (range (m + 1)) (range m) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt (P i) hd).le))
  obtain ⟨i, hi, j, hj, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range m).card < (range (m + 1)).card) maps
  rcases hne.lt_or_gt with h | h
  · exact ⟨i, j, h, Nat.le_of_lt_succ (mem_range.mp hj), heq⟩
  · exact ⟨j, i, h, Nat.le_of_lt_succ (mem_range.mp hi), heq.symm⟩

/-- Subtract the quotients. The residual error comes from a single bin. -/
private lemma quotient_difference {x y s w d : ℕ} (hw : 0 < w)
    (hxy : x + s = y) (bin : x % d / w = y % d / w) :
    s ≤ (y / d - x / d) * d + w ∧ (y / d - x / d) * d ≤ s + w := by
  have hx := Nat.div_add_mod' x d
  have hy := Nat.div_add_mod' y d
  have h₁ := Nat.div_add_mod' (x % d) w
  have h₂ := Nat.div_add_mod' (y % d) w
  rw [bin] at h₁
  have h₃ := Nat.mod_lt (x % d) hw
  have h₄ := Nat.mod_lt (y % d) hw
  rw [Nat.sub_mul]
  omega

/-- From d distinct indices take at most ⌊d/(2C)⌋ + 1 initial terms.
Their sum is bounded by dL, so the difference of any two prefix quotients
lies in [0,L]. Choosing the prefixes by residue gives a nonempty block. -/
theorem near_block (f : ℕ → ℕ) (T : Finset ℕ) (C d L : ℕ)
    (hC : 0 < C) (hd : 2 * C < d) (size : d ≤ T.card)
    (top : ∀ i ∈ T, f i ≤ C * L) :
    ∃ U ⊆ T, U.Nonempty ∧ ∃ q : ℕ, q ≤ L ∧
      (∑ i ∈ U, f i) ≤ q * d + 2 * C ∧ q * d ≤ (∑ i ∈ U, f i) + 2 * C := by
  let e (k : ℕ) : ℕ :=
    if hk : k < T.card then (T.equivFin.symm ⟨k, hk⟩).val else 0
  have inT (k : ℕ) (hk : k < T.card) : e k ∈ T := by
    dsimp [e]
    rw [dite_eq_left hk]
    exact (T.equivFin.symm ⟨k, hk⟩).property
  let P (k : ℕ) := ∑ i ∈ range k, f (e i)
  obtain ⟨a, b, hab, hb, bin⟩ := close_prefixes P (w := 2 * C) (show 0 < d by omega)
  have hbc : b * C ≤ d := by
    have h := Nat.div_mul_le_self d (2 * C)
    rw [mul_left_comm] at h
    have hb' := Nat.mul_le_mul_right C hb
    rw [Nat.add_mul, Nat.one_mul] at hb'
    omega
  have hbT := (Nat.le_mul_of_pos_right b hC).trans (hbc.trans size)
  have small : P b / d ≤ L := by
    apply Nat.div_le_of_le_mul
    have h := sum_le_card_nsmul (range b) (fun i => f (e i)) (C * L)
      fun i hi => top _ (inT i ((mem_range.mp hi).trans_le hbT))
    rw [card_range, smul_eq_mul, ← mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_right L hbc)
  have valid (i : ℕ) (hi : i ∈ Ico a b) : i < T.card :=
    (mem_Ico.mp hi).2.trans_le hbT
  have sub : (Ico a b).image e ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact inT i (valid i hi)
  have inj : Set.InjOn e (Ico a b) := by
    intro i hi j hj he
    dsimp [e] at he
    rw [dite_eq_left (valid i hi), dite_eq_left (valid j hj)] at he
    exact congrArg Fin.val (T.equivFin.symm.injective (Subtype.ext he))
  refine ⟨(Ico a b).image e, sub, (nonempty_Ico.mpr hab).image e, P b / d - P a / d,
    (Nat.sub_le _ _).trans small, ?_⟩
  rw [sum_image inj]
  exact quotient_difference (by omega : 0 < 2 * C)
    (sum_range_add_sum_Ico (fun i => f (e i)) hab.le) bin

end SmallDensity

