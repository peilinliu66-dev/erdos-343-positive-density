import Common

/-!
# Extending long progressions with a fixed step

The seed and an independent reserve use disjoint occurrence indices. At scale
L the reserve provides at least L/K indices. A block of d of them extends the
length by at least K*d, which pays for the d newly unavailable indices.
-/

namespace SmallDensity
open Finset

/-- In the absence of an infinite progression, each bounded interval of
values contains only finitely many labelled occurrences. -/
lemma low_cover (f : ℕ → ℕ) (pos : ∀ i, 0 < f i) (no : ¬ Progression f) (M : ℕ) :
    ∃ V : Finset ℕ, ∀ i, f i < M → i ∈ V := by
  induction M with
  | zero => exact ⟨∅, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ M ih =>
    obtain ⟨V, hV⟩ := ih
    by_contra h
    have fresh (T : Finset ℕ) : ∃ i, f i = M ∧ i ∉ T := by
      by_contra full
      apply h
      refine ⟨V ∪ T, fun i hi => ?_⟩
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hM | hM
      · exact mem_union_right _ (by_contra fun ht => full ⟨i, hM, ht⟩)
      · exact mem_union_left _ (hV i hM)
    obtain ⟨i, hi, _⟩ := fresh ∅
    apply no
    refine ⟨0, M, hi ▸ pos i, fun k => ?_⟩
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨j, hj, hjT⟩ := fresh T
      exact ⟨insert j T, by rw [sum_insert hjT, hj, hT, Nat.succ_mul, zero_add,
        zero_add, add_comm M]⟩

/-- Taking the average of an EGZ block controls the shift in units of d. -/
private lemma reserve_block (f : ℕ → ℕ) (d A L : ℕ) (T : Finset ℕ)
    (hd : 0 < d) (count : 2 * d ≤ T.card) (bounds : ∀ i ∈ T, A ≤ f i ∧ f i ≤ L) :
    ∃ U ⊆ T, U.card = d ∧ ∃ q : ℕ, A ≤ q ∧ q ≤ L ∧ ∑ i ∈ U, f i = d * q := by
  obtain ⟨U, hu, hc, hsum⟩ := ZMod.erdos_ginzburg_ziv
    (fun i => (f i : ZMod d)) (s := T) (by omega)
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hsum
  obtain ⟨q, hq⟩ := hsum
  refine ⟨U, hu, hc, q, ?_, ?_, hq⟩
  · apply Nat.le_of_mul_le_mul_left (c := d) _ hd
    rw [← hq]
    simpa only [hc, smul_eq_mul] using
      card_nsmul_le_sum U f A (fun i hi => (bounds i (hu hi)).1)
  · apply Nat.le_of_mul_le_mul_left (c := d) _ hd
    rw [← hq]
    simpa only [hc, smul_eq_mul] using
      sum_le_card_nsmul U f L (fun i hi => (bounds i (hu hi)).2)

/-- The two intervals of indices [0,L] and [q,L+q] cover [0,L+q]. -/
lemma shift_segment {f : ℕ → ℕ} {V U : Finset ℕ} {b d L q : ℕ}
    (seg : Folkman.Segment f V b d L) (fresh : Disjoint V U)
    (sum : ∑ i ∈ U, f i = d * q) (hq : q ≤ L) :
    Folkman.Segment f (V ∪ U) b d (L + q) := by
  intro k hk
  by_cases small : k ≤ L
  · obtain ⟨W, hW, hw⟩ := seg k small
    exact ⟨W, hW.trans subset_union_left, hw⟩
  have h : q + (k - q) = k := Nat.add_sub_of_le (by omega)
  obtain ⟨W, hW, hw⟩ := seg (k - q) (by omega)
  refine ⟨U ∪ W, union_subset subset_union_right (hW.trans subset_union_left), ?_⟩
  rw [sum_union (fresh.symm.mono_right hW), sum, hw, Nat.mul_comm d q,
    ← Nat.add_assoc, Nat.add_comm (q * d), Nat.add_assoc, ← Nat.add_mul, h]

/-- For a fixed step, arbitrarily long finite seeds disjoint from a reserve
of positive lower density suffice. Only one of these seeds is used. -/
theorem fixed_step (f : ℕ → ℕ) (R : Set ℕ) (K d : ℕ) (hK : 0 < K)
    (hd : 0 < d) (pos : ∀ i, 0 < f i) (dense : DenseIn f R K)
    (seeds : ∀ L, ∃ (b : ℕ) (S : Finset ℕ), (∀ i ∈ S, i ∉ R) ∧ Folkman.Segment f S b d L) :
    Progression f := by
  by_contra no
  obtain ⟨N, hN⟩ := dense
  obtain ⟨F, hF⟩ := low_cover f pos no (K * d)
  let L₀ := N + K * (F.card + 2 * d)
  obtain ⟨b, S, away, seed⟩ := seeds L₀
  apply no
  refine ⟨b, d, hd, fun k => ?_⟩
  -- V consists of the initial exclusions F and all blocks used so far.
  have grow (m : ℕ) : ∃ (V : Finset ℕ) (L : ℕ),
      F ⊆ V ∧ N ≤ L ∧ m ≤ L ∧ K * (V.card + 2 * d) ≤ L ∧
      Folkman.Segment f (S ∪ V) b d L := by
    induction m with
    | zero =>
      refine ⟨F, L₀, Subset.refl _, Nat.le_add_right _ _, Nat.zero_le _,
        Nat.le_add_left _ _, fun j hj => ?_⟩
      obtain ⟨W, hw, hsum⟩ := seed j hj
      exact ⟨W, hw.trans subset_union_left, hsum⟩
    | succ m ih =>
      obtain ⟨V, L, incl, hn, hm, charge, seg⟩ := ih
      obtain ⟨T, inR, size, top⟩ := hN L hn
      have room := Nat.le_of_mul_le_mul_left (charge.trans size) hK
      have count : 2 * d ≤ (T \ V).card := (show 2 * d ≤ T.card - V.card by
        omega).trans (le_card_sdiff V T)
      have bounds (i : ℕ) (hi : i ∈ T \ V) : K * d ≤ f i ∧ f i ≤ L := by
        obtain ⟨hiT, hiV⟩ := mem_sdiff.mp hi
        exact ⟨Nat.le_of_not_lt (fun h => hiV (incl (hF i h))), top i hiT⟩
      obtain ⟨U, hu, card, q, lo, hi, sum⟩ :=
        reserve_block f d (K * d) L (T \ V) hd count bounds
      have fresh : Disjoint (S ∪ V) U := by
        refine disjoint_left.mpr fun i hsu hi => ?_
        obtain ⟨hiT, hiV⟩ := mem_sdiff.mp (hu hi)
        exact (mem_union.mp hsu).elim (fun h => away i h (inR i hiT)) hiV
      have qpos : 1 ≤ q := (Nat.mul_pos hK hd).trans_le lo
      refine ⟨V ∪ U, L + q, incl.trans subset_union_left, hn.trans (Nat.le_add_right _ _),
        Nat.add_le_add hm qpos, ?_, ?_⟩
      · have hcard := card_union_le V U
        rw [card] at hcard
        calc
          _ ≤ K * (V.card + 2 * d + d) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ L + q := by rw [Nat.mul_add K (V.card + 2 * d)]; exact Nat.add_le_add charge lo
      · rw [← union_assoc]
        exact shift_segment seg fresh sum hi
  obtain ⟨V, L, _, _, hk, _, seg⟩ := grow k
  obtain ⟨U, _, eq⟩ := seg k hk
  exact ⟨U, eq⟩

end SmallDensity
