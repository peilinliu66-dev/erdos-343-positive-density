import Pair

/-!
# Progressions from an arbitrary finite linear density

We use Folkman.finite_block from lluiseriksson/Folkman343.
Indices label occurrences throughout.
-/
namespace SmallDensity
open Finset

private def below (g : ℕ → ℕ) (D : Finset ℕ) (t : ℕ) :=
  D.filter fun i => g i < t

private theorem denseFinite (g : ℕ → ℕ) (D : Finset ℕ) (T : ℕ)
    (ht : 0 < T) (hg : ∀ i ∈ D, 0 < g i ∧ g i ≤ T)
    (size : 1024 * T ≤ D.card) :
    ∃ b d : ℕ, 0 < d ∧ d ≤ 2 * T ∧ Folkman.Segment g D b d T := by
  classical
  let bad := fun t : ℕ => (below g D t).card < 256 * t
  have first : bad 1 := by
    have e : below g D 1 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi, hv⟩ := mem_filter.mp hi
      exact (Nat.not_lt_of_le (hg i hi).1) hv
    simp [bad, e]
  let n := Nat.findGreatest bad T
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_findGreatest ht first)
  have nT : n ≤ T := Nat.findGreatest_le _
  have low : (below g D n).card < 256 * n := Nat.findGreatest_spec ht first
  have supply (L : ℕ) (hL : n < L) (hT : L ≤ 2 * T) :
      256 * L ≤ (below g D L).card := by
    by_cases cmp : L ≤ T
    · exact Nat.le_of_not_gt (Nat.findGreatest_is_greatest (P := bad) hL cmp)
    have eq : below g D L = D := filter_true_of_mem (fun i hi => (hg i hi).2.trans_lt (by omega))
    rw [eq]
    omega
  let window := fun L : ℕ => below g D L \ below g D n
  have win (L : ℕ) (hL : n < L) (hT : L ≤ 2 * T) :
      256 * L ≤ (window L).card + 256 * n :=
    (supply L hL hT).trans (card_le_card_sdiff_add_card.trans (Nat.add_le_add_left low.le _))
  have val (L : ℕ) (i : ℕ) (hi : i ∈ window L) :
      i ∈ D ∧ n ≤ g i ∧ g i < L := by
    obtain ⟨h, e⟩ := mem_sdiff.mp hi
    obtain ⟨a, b⟩ := mem_filter.mp h
    exact ⟨a, Nat.le_of_not_gt (fun hlt => e (mem_filter.mpr ⟨a, hlt⟩)), b⟩
  obtain ⟨I, hi, hi'⟩ := exists_subset_card_eq
    (show 256 * n ≤ (window (2 * n)).card by have := win (2*n) (by omega) (by omega); omega)
  obtain ⟨b, d, hd, ds, seg⟩ := Folkman.finite_block (f := g) hn
    (fun i h => (val _ i (hi h)).2) hi'.ge
  have grow (j : ℕ) (hj : j ≤ T) :
      ∃ (V : Finset ℕ) (L : ℕ), V ⊆ D ∧ 8 * n ≤ L ∧ j ≤ L ∧
        V.card ≤ 32 * L ∧ Folkman.Segment g V b d L := by
    induction j with
    | zero =>
      exact ⟨I, 8*n, fun i h => (val _ i (hi h)).1, le_rfl, Nat.zero_le _, by omega, seg⟩
    | succ j ih =>
      obtain ⟨V, L, vd, big, h, count, run⟩ := ih (by omega)
      by_cases stop : j + 1 ≤ L
      · exact ⟨V, L, vd, big, stop, count, run⟩
      let fresh := window L \ V
      have supply' : 2 * d - 1 ≤ fresh.card := by
        have := win L (by omega) (by omega)
        have card : (window L).card ≤ fresh.card + V.card := card_le_card_sdiff_add_card
        omega
      obtain ⟨U, sub, card, hz⟩ := ZMod.erdos_ginzburg_ziv (fun i => (g i : ZMod d)) supply'
      rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hz
      obtain ⟨q, eq⟩ := hz
      have bounds (i) (hi : i ∈ U) := val L i (mem_sdiff.mp (sub hi)).1
      have a := card_nsmul_le_sum U g n (fun i hi => (bounds i hi).2.1)
      have z := sum_le_card_nsmul U g L (fun i hi => (bounds i hi).2.2.le)
      rw [card, smul_eq_mul, eq] at a z
      have qn := Nat.le_of_mul_le_mul_left a hd
      have ql := Nat.le_of_mul_le_mul_left z hd
      have dis : Disjoint V U := disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp (sub h2)).2 h1)
      refine ⟨V ∪ U, L + q, union_subset vd (fun i hi => (bounds i hi).1), by omega,
        by omega, by rw [card_union_of_disjoint dis, card]; omega, ?_⟩
      intro k hk
      by_cases inRange : k ≤ L
      · obtain ⟨W, hW, sum⟩ := run k inRange
        exact ⟨W, hW.trans subset_union_left, sum⟩
      obtain ⟨W, hW, sum⟩ := run (k - q) (by omega)
      refine ⟨W ∪ U, union_subset_union hW (Subset.refl _), ?_⟩
      rw [sum_union (dis.mono_left hW), sum, eq, mul_comm d q, add_assoc, ← add_mul,
        Nat.sub_add_cancel (by omega)]
  obtain ⟨V, L, vd, _, tl, _, run⟩ := grow T le_rfl
  refine ⟨b, d, hd, by omega, ?_⟩
  intro k hk
  obtain ⟨W, hW, sum⟩ := run k (hk.trans tl)
  exact ⟨W, hW.trans vd, sum⟩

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
    Folkman.Segment f S 0 x (S.filter fun i => f i = x).card := by
  intro k hk
  obtain ⟨V, hV, size⟩ := exists_subset_card_eq hk
  refine ⟨V, hV.trans (filter_subset _ _), ?_⟩
  have same : ∀ i ∈ V, f i = x := fun i hi => (mem_filter.mp (hV hi)).2
  rw [sum_congr (rfl : V = V) same, sum_const, size, smul_eq_mul, Nat.zero_add]


/-- Arbitrary positive linear density gives a progression of comparable length. -/
theorem make_seed (K : ℕ) (hK : 0 < K) :
    ∃ B : ℕ, 0 < B ∧ ∀ (f : ℕ → ℕ) (S : Finset ℕ) (N : ℕ),
      0 < N → N ≤ K * S.card → (∀ i ∈ S, 0 < f i ∧ f i ≤ N) →
      ∃ b d L : ℕ, 0 < d ∧ d ≤ N ∧ N ≤ B * L ∧ Folkman.Segment f S b d L := by
  let Q := 4096 * K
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
  have supply : 1024 * T ≤ (range m).card := by
    have cmp : K * (4096 * T) ≤ K * S.card := by
      rw [← Nat.mul_assoc, Nat.mul_comm K 4096]
      exact lo.trans many
    have := Nat.le_of_mul_le_mul_left cmp hK
    rw [card_range]
    omega
  obtain ⟨b, d, hd, ds, seg⟩ := denseFinite g (range m) T ht hg supply
  refine ⟨a + b, d, T, hd, ds.trans ((Nat.mul_le_mul_right T hQ).trans lo),
    up.le.trans (Nat.mul_le_mul_right T big), ?_⟩
  intro k hk
  obtain ⟨U, s, eq⟩ := seg k hk
  obtain ⟨V, subV, sum⟩ := lift U s
  exact ⟨V, subV, by rw [sum, eq, add_assoc]⟩

end SmallDensity
