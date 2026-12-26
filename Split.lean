import EGZ

/-!
# Splitting the occurrences and eliminating small differences

A linear counting bound lets us choose an injective sequence of occurrences
with a linear bound on their values. Its odd positions supply an independent
reserve. If a positive difference persists outside every finite set of even
positions, repeated choices yield arbitrarily long segments of that fixed
step. The extension theorem would then give an infinite progression.
-/

namespace SmallDensity

open Finset

/-- At stage n, at least n+1 eligible occurrences are available, regardless of
the order of the sequence and of the multiplicities of individual values. -/
private lemma choose_occurrences (f : ℕ → ℕ) (K : ℕ) (hK : 0 < K)
    (dense : DenseIn f Set.univ K) :
    ∃ (n₀ : ℕ) (a : ℕ → ℕ), Function.Injective a ∧
      ∀ n, f (a n) ≤ n₀ + K * (n + 1) := by
  classical
  obtain ⟨n₀, hdense⟩ := dense
  have pick (n : ℕ) (u : ∀ j : ℕ, j < n → ℕ) :
      ∃ i, f i ≤ n₀ + K * (n + 1) ∧ ∀ j (hj : j < n), u j hj ≠ i := by
    obtain ⟨S, _, hS, hb⟩ := hdense (n₀ + K * (n + 1)) (by omega)
    let g : Fin n → ℕ := fun j => u j.val j.isLt
    have size : n + 1 ≤ S.card := Nat.le_of_mul_le_mul_left (by omega) hK
    have used : (univ.image g).card ≤ n := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_image_le (f := g) (s := univ))
    obtain ⟨i, hi, fresh⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt used size)
    exact ⟨i, hb i hi, fun j hj eq => fresh (mem_image.mpr ⟨⟨j, hj⟩, mem_univ _, eq⟩)⟩
  choose next hnext using pick
  let a := Nat.strongRec (motive := fun _ => ℕ) next
  have step (n : ℕ) : f (a n) ≤ n₀ + K * (n + 1) ∧ ∀ j < n, a j ≠ a n := by
    have eq : a n = next n (fun j _ => a j) := Nat.strongRec_eq next n
    rw [eq]
    exact hnext n _
  refine ⟨n₀, a, ?_, fun n => (step n).1⟩
  intro m n eq
  rcases lt_trichotomy m n with h | h | h
  · exact ((step n).2 m h eq).elim
  · exact h
  · exact ((step m).2 n h eq.symm).elim

private lemma dense_range {f a : ℕ → ℕ} {n₀ K : ℕ} (hK : 0 < K)
    (inj : Function.Injective a) (bound : ∀ n, f (a n) ≤ n₀ + 2 * K * (n + 1)) :
    DenseIn f (Set.range a) (4 * K) := by
  refine ⟨2 * n₀ + 4 * K, fun N hN => ?_⟩
  let m := N / (4 * K) + 1
  refine ⟨(range m).image a, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact ⟨j, rfl⟩
  · rw [card_image_of_injective _ inj, card_range]
    exact (Nat.lt_mul_div_succ N (show 0 < 4 * K by omega)).le
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have hjm : j + 1 ≤ m := mem_range.mp hj
    have hprod := Nat.mul_le_mul_left (2 * K) hjm
    apply (bound j).trans
    dsimp [m] at hprod
    nlinarith [Nat.div_mul_le_self N (4 * K)]

/-- Splitting by parity is applied only after choosing the occurrences. -/
private lemma dense_halves (f : ℕ → ℕ) (K : ℕ) (hK : 0 < K)
    (dense : DenseIn f Set.univ K) :
    ∃ A R : Set ℕ, Disjoint A R ∧ DenseIn f A (4 * K) ∧ DenseIn f R (4 * K) := by
  obtain ⟨n₀, a, inj, bound⟩ := choose_occurrences f K hK dense
  refine ⟨Set.range (fun n => a (2 * n)), Set.range (fun n => a (2 * n + 1)), ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, he⟩
    have := inj he
    omega
  · apply dense_range (n₀ := n₀) hK
    · intro i j he
      have := inj he
      omega
    · intro i
      exact (bound _).trans (by nlinarith)
  · apply dense_range (n₀ := n₀) hK
    · intro i j he
      have := inj he
      omega
    · intro i
      exact (bound _).trans (by nlinarith)

/-- Deleting finitely many occurrences changes the threshold, but we can
use the same loss of a factor two for every finite deletion. -/
private lemma dense_delete {f : ℕ → ℕ} {A : Set ℕ} {K : ℕ}
    (dense : DenseIn f A K) (T : Finset ℕ) :
    DenseIn f (A \ (T : Set ℕ)) (2 * K) := by
  obtain ⟨n₀, hdense⟩ := dense
  refine ⟨n₀ + 2 * K * T.card, fun N hN => ?_⟩
  obtain ⟨S, hS, size, bound⟩ := hdense N (by omega)
  refine ⟨S \ T, ?_, ?_, fun i hi => bound i (mem_sdiff.mp hi).1⟩
  · intro i hi
    obtain ⟨hiS, hiT⟩ := mem_sdiff.mp hi
    exact ⟨hS i hiS, hiT⟩
  · have h : S.card ≤ (S \ T).card + T.card := by
      have := le_card_sdiff T S
      omega
    nlinarith [Nat.mul_le_mul_left K h]

/-- Each new pair of sums may use common occurrences internally. Only
disjointness from the previous pairs is necessary, since exactly one of
the two representations is chosen in any given sum. -/
private lemma difference_seeds {f : ℕ → ℕ} {A : Set ℕ} {d : ℕ}
    (pairs : ∀ T : Finset ℕ, ∃ U V : Finset ℕ,
      (∀ i ∈ U, i ∈ A \ (T : Set ℕ)) ∧ (∀ i ∈ V, i ∈ A \ (T : Set ℕ)) ∧
      (∑ i ∈ U, f i) = (∑ i ∈ V, f i) + d) (L : ℕ) :
    ∃ (b : ℕ) (S : Finset ℕ), (∀ i ∈ S, i ∈ A) ∧ Folkman.Segment f S b d L := by
  induction L with
  | zero =>
    refine ⟨0, ∅, by simp, ?_⟩
    intro k hk
    have : k = 0 := by omega
    exact ⟨∅, Subset.refl _, by simp [this]⟩
  | succ L ih =>
    obtain ⟨b, S, hS, seg⟩ := ih
    obtain ⟨U, V, hU, hV, diff⟩ := pairs S
    refine ⟨b + ∑ i ∈ V, f i, S ∪ (U ∪ V), ?_, ?_⟩
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact hS i hi
      rcases mem_union.mp hi with hi | hi
      · exact (hU i hi).1
      · exact (hV i hi).1
    · intro k hk
      by_cases small : k ≤ L
      · obtain ⟨W, hW, eq⟩ := seg k small
        have dis : Disjoint W V :=
          disjoint_right.mpr fun i hi hw => (hV i hi).2 (hW hw)
        refine ⟨W ∪ V, union_subset_union hW subset_union_right, ?_⟩
        rw [sum_union dis, eq]
        omega
      · obtain ⟨W, hW, eq⟩ := seg L (le_refl _)
        have dis : Disjoint W U :=
          disjoint_right.mpr fun i hi hw => (hU i hi).2 (hW hw)
        refine ⟨W ∪ U, union_subset_union hW subset_union_left, ?_⟩
        rw [sum_union dis, eq, diff, show k = L + 1 by omega, Nat.succ_mul]
        omega

/-- A finite set of forbidden differences can be eliminated by a single
finite deletion. The deletion may depend on D, unlike the density loss. -/
private lemma eliminate_differences {f : ℕ → ℕ} {A : Set ℕ}
    (kill : ∀ d : ℕ, 0 < d → ∃ T : Finset ℕ, ∀ U V : Finset ℕ,
      (∀ i ∈ U, i ∈ A \ (T : Set ℕ)) → (∀ i ∈ V, i ∈ A \ (T : Set ℕ)) →
      (∑ i ∈ U, f i) ≠ (∑ i ∈ V, f i) + d) (D : ℕ) :
    ∃ T : Finset ℕ, Separated f (A \ (T : Set ℕ)) D := by
  induction D with
  | zero =>
    refine ⟨∅, fun U V _ _ h h' => ?_⟩
    omega
  | succ D ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨T, hT⟩ := kill (D + 1) (by omega)
    refine ⟨S ∪ T, ?_⟩
    intro U V hU hV h h'
    have left : A \ (↑(S ∪ T : Finset ℕ) : Set ℕ) ⊆ A \ (S : Set ℕ) :=
      fun _ hi => ⟨hi.1, fun h => hi.2 (mem_union_left _ h)⟩
    have right : A \ (↑(S ∪ T : Finset ℕ) : Set ℕ) ⊆ A \ (T : Set ℕ) :=
      fun _ hi => ⟨hi.1, fun h => hi.2 (mem_union_right _ h)⟩
    have neq := hT U V (fun i hi => right (hU i hi)) (fun i hi => right (hV i hi))
    have neq' := hT V U (fun i hi => right (hV i hi)) (fun i hi => right (hU i hi))
    exact hS U V (fun i hi => left (hU i hi)) (fun i hi => left (hV i hi))
      (by omega) (by omega)

/-- The density constant of the separated subfamily is independent of D.
This allows a later argument to choose D using that constant. -/
theorem split_separated (f : ℕ → ℕ) (K : ℕ) (hK : 0 < K)
    (pos : ∀ i, 0 < f i) (dense : DenseIn f Set.univ K)
    (no : ¬ Progression f) :
    ∃ K' : ℕ, 0 < K' ∧ ∀ D : ℕ, ∃ A : Set ℕ, DenseIn f A K' ∧ Separated f A D := by
  obtain ⟨A, R, dis, hA, hR⟩ := dense_halves f K hK dense
  refine ⟨2 * (4 * K), by omega, fun D => ?_⟩
  have kill (d : ℕ) (hd : 0 < d) : ∃ T : Finset ℕ, ∀ U V : Finset ℕ,
      (∀ i ∈ U, i ∈ A \ (T : Set ℕ)) → (∀ i ∈ V, i ∈ A \ (T : Set ℕ)) →
      (∑ i ∈ U, f i) ≠ (∑ i ∈ V, f i) + d := by
    by_contra! pairs
    apply no
    apply fixed_step f R (4 * K) d (by omega) hd pos hR
    intro L
    obtain ⟨b, S, hS, seg⟩ := difference_seeds pairs L
    exact ⟨b, S, fun i hi => Set.disjoint_left.mp dis (hS i hi), seg⟩
  obtain ⟨T, sep⟩ := eliminate_differences kill D
  exact ⟨_, dense_delete hA T, sep⟩

end SmallDensity
