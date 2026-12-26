import Pair
import OrderCut
import Boost

namespace SmallDensity
open Finset

private theorem heavyValue (f : ℕ → ℕ) (S R : Finset ℕ) (T q : ℕ)
    (ht : 0 < T) (small : ∀ i ∈ R, f i < q * T)
    (single : ∀ i ∈ R, ∀ j ∈ R, f i / T = f j / T → f i = f j)
    (sub : R ⊆ S) (pos : 0 < R.card) :
    ∃ x ∈ f '' (S : Set ℕ), R.card ≤ q * (S.filter fun i => f i = x).card := by
  let bins := fun i => f i / T
  have few : (R.image bins).card ≤ q := by
    rw [← card_range q]
    apply card_le_card
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr (small i hi))
  let freq := fun a => (R.filter fun i => bins i = a).card
  obtain ⟨a, ha, max⟩ := (R.image bins).exists_max_image freq
    ((card_pos.mp pos).image bins)
  have bound := card_le_mul_card_image (f := bins) R (freq a) max
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  refine ⟨f i, ⟨i, sub hi, rfl⟩, ?_⟩
  have hf : freq (bins i) ≤ (S.filter fun j => f j = f i).card := by
    apply card_le_card
    intro j hj
    obtain ⟨h, eq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨sub h, single j h i hi eq⟩
  exact bound.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul few hf)

private theorem sameValue (f : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :
    Segment f S 0 x (S.filter fun i => f i = x).card := by
  intro k hk
  obtain ⟨V, hV, size⟩ := exists_subset_card_eq hk
  refine ⟨V, hV.trans (filter_subset _ _), ?_⟩
  have same : ∀ i ∈ V, f i = x := fun i hi => (mem_filter.mp (hV hi)).2
  rw [sum_congr (rfl : V = V) same, sum_const, size, smul_eq_mul, Nat.zero_add]

/-- A family of 32N labelled terms in [1,N] has a subset-sum segment with
length parameter N. The extra bound E keeps the step below the largest
term of the recursive instance, which is needed for the reserve. -/
theorem denseFinite (f : ℕ → ℕ) (S : Finset ℕ) (N E : ℕ) (pos : 0 < N)
    (bound : ∀ i ∈ S, 0 < f i ∧ f i ≤ N)
    (cap : ∀ i ∈ S, f i ≤ E) (size : 32 * N ≤ S.card) :
    ∃ b d : ℕ, 0 < d ∧ d ≤ E ∧ d ≤ N ∧ Segment f S b d N := by
  induction N using Nat.strong_induction_on generalizing f S E with
  | h N ih =>
    by_cases repeatN : ∃ i ∈ S, N ≤ (S.filter fun j => f j = f i).card
    · obtain ⟨i, hi, many⟩ := repeatN
      refine ⟨0, f i, (bound i hi).1, cap i hi, (bound i hi).2, ?_⟩
      exact fun k hk => sameValue f S (f i) k (hk.trans many)
    push Not at repeatN
    have nonempty : 0 < S.card := by omega
    have large : 4 ≤ N := by
      by_contra! short
      obtain ⟨x, ⟨i, hi, rfl⟩, mass⟩ := heavyValue f S S 1 4 (by decide)
        (fun i hi => (bound i hi).2.trans_lt short)
        (fun _ _ _ _ h => by simpa only [Nat.div_one] using h) (Subset.refl _) nonempty
      have := repeatN i hi
      omega
    obtain ⟨i₀, h₀⟩ := card_pos.mp nonempty
    have hE := (bound i₀ h₀).1.trans_le (cap i₀ h₀)
    let T := N / 4
    let U := min T E
    have ht : 0 < T := by unfold T; omega
    have lt : T < N := by unfold T; omega
    have hu : 0 < U := lt_min ht hE
    have hUT : U ≤ T := min_le_left _ _
    have hUE : U ≤ E := min_le_right _ _
    have bins (i : ℕ) (hi : i ∈ S) : f i < 8 * U := by
      have := (bound i hi).2
      have := cap i hi
      unfold U T
      omega
    -- Pair within at most eight bins. Each unpaired bin has only one value.
    obtain ⟨R, m, g, a, sub, count, single, hg, lift⟩ := make_pairs f S U hu
    have few : R.card < 8 * N := by
      by_cases hr : 0 < R.card
      · obtain ⟨x, ⟨i, hi, rfl⟩, mass⟩ := heavyValue f S R U 8 hu
          (fun i hi => bins i (sub hi)) single sub hr
        have := repeatN i hi
        omega
      omega
    have supply : 32 * T + (N + 2 * T) ≤ (range m).card := by
      rw [card_range]
      unfold T
      omega
    -- Recurse on the 32T smallest differences. The others all dominate the step.
    obtain ⟨A, subA, sizeA, cut⟩ := order_cut g (range m) (32 * T) (by omega)
    obtain ⟨r, hr, maxA⟩ := A.exists_max_image g (card_pos.mp (by omega))
    have band (j : ℕ) (hj : j ∈ range m) : 0 < g j ∧ g j ≤ T :=
      ⟨(hg j hj).1, (hg j hj).2.trans hUT⟩
    obtain ⟨b, d, hd, step, dt, seg⟩ :=
      ih T lt g A (g r) ht (fun j hj => band j (subA hj)) maxA sizeA.ge
    have reserve : N + 2 * d ≤ (range m \ A).card := by
      rw [card_sdiff_of_subset subA]
      omega
    have fit (j : ℕ) (hj : j ∈ range m \ A) : d ≤ g j ∧ g j ≤ T :=
      ⟨step.trans (cut r hr j hj), (band j (mem_sdiff.mp hj).1).2⟩
    have full := boost hd lt.le fit Finset.disjoint_sdiff reserve seg
    rw [union_sdiff_of_subset subA] at full
    -- Switching a pair to its larger endpoint realizes the corresponding difference.
    refine ⟨a + b, d, hd, step.trans ((hg r (subA hr)).2.trans hUE), dt.trans lt.le, ?_⟩
    intro k hk
    obtain ⟨W, subW, sum⟩ := full k hk
    obtain ⟨V, subV, eq⟩ := lift W subW
    exact ⟨V, subV, by rw [eq, sum, add_assoc]⟩

/-- Arbitrary positive linear density gives a progression of comparable length. -/
theorem make_seed (K : ℕ) (hK : 0 < K) :
    ∃ B : ℕ, 0 < B ∧ ∀ (f : ℕ → ℕ) (S : Finset ℕ) (N : ℕ),
      0 < N → N ≤ K * S.card → (∀ i ∈ S, 0 < f i ∧ f i ≤ N) →
      ∃ b d L : ℕ, 0 < d ∧ d ≤ N ∧ N ≤ B * L ∧ Segment f S b d L := by
  let Q := 128 * K
  let q := 2 * Q
  have hQ : 2 ≤ Q := by unfold Q; omega
  have hq : 0 < q := by unfold q; omega
  let B := K * (2 * q)
  have big : q ≤ B :=
    le_trans (by omega : q ≤ 2*q) (Nat.le_mul_of_pos_left (2*q) hK)
  refine ⟨B, hq.trans_le big, ?_⟩
  intro f S N pos many bound
  have alive : 0 < S.card := by
    by_contra! h
    rw [show S.card = 0 by omega, Nat.mul_zero] at many
    omega
  by_cases short : N < Q
  · obtain ⟨i, hi⟩ := card_pos.mp alive
    have cp : 1 ≤ (S.filter fun j => f j = f i).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
    exact ⟨0, f i, _, (bound i hi).1, (bound i hi).2,
      le_trans (by unfold q at big; omega : N ≤ B) (Nat.le_mul_of_pos_right _ cp),
      sameValue f S (f i)⟩
  let T := N / Q
  have ht : 0 < T := Nat.div_pos (by omega) (by omega)
  have lo : Q * T ≤ N := Nat.mul_div_le _ _
  have up : N < q * T := by
    have h : N < Q * (T + 1) := Nat.lt_mul_div_succ _ (by omega)
    apply h.trans_le
    unfold q
    rw [Nat.mul_assoc 2 Q T, Nat.mul_left_comm 2 Q T]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨R, m, g, a, sub, size, single, hg, lift⟩ := make_pairs f S T ht
  by_cases heavy : S.card ≤ 2 * R.card
  · obtain ⟨x, ⟨i, hi, rfl⟩, mass⟩ := heavyValue f S R T q ht
      (fun i hi => (bound i (sub hi)).2.trans_lt up) single sub (by omega)
    refine ⟨0, f i, _, (bound i hi).1, (bound i hi).2, ?_, sameValue f S (f i)⟩
    unfold B
    rw [mul_assoc, mul_assoc]
    exact many.trans (Nat.mul_le_mul_left _ (heavy.trans (Nat.mul_le_mul_left 2 mass)))
  have supply : 32 * T ≤ (range m).card := by
    have cmp : K * (128 * T) ≤ K * S.card := by
      rw [← Nat.mul_assoc, Nat.mul_comm K 128]
      exact lo.trans many
    have := Nat.le_of_mul_le_mul_left cmp hK
    rw [card_range]
    omega
  obtain ⟨b, d, hd, _, ds, seg⟩ := denseFinite g (range m) T T ht hg (fun i hi => (hg i hi).2) supply
  refine ⟨a + b, d, T, hd, ds.trans ((Nat.le_mul_of_pos_left T (by omega : 0 < Q)).trans lo),
    up.le.trans (Nat.mul_le_mul_right T big), ?_⟩
  intro k hk
  obtain ⟨U, s, eq⟩ := seg k hk
  obtain ⟨V, subV, sum⟩ := lift U s
  exact ⟨V, subV, by rw [sum, eq, add_assoc]⟩

end SmallDensity
