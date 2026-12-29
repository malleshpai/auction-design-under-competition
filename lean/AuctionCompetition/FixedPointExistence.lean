import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Finite.Perm

/-!
# Auction Design under Competition: Fixed-Point Existence & Priority-Order Vickrey Foundations

Self-contained proofs of four foundational pillars supporting Mallesh M. Pai,
*Auction Design under Competition*:

1. **Sperner's Lemma, Brouwer's Fixed-Point Theorem on `Δ^d`, Product-Simplex Brouwer,
   and Nash (1951) Symmetric Mixed Equilibrium**:
   - Combinatorial Sperner's lemma (`sperner_lemma_odd`, `sperner_lemma`) on the Kuhn /
     Freudenthal triangulation of the discrete `d`-simplex.
   - Brouwer's fixed-point theorem on `stdSimplex d` (`brouwer_stdSimplex`) and on finite
     products of simplices (`brouwer_prod_stdSimplex`).
   - Nash (1951) symmetric mixed equilibrium existence (`nash_symmetric_mixed_eq`) and
     product-simplex binwise Nash existence (`nash_prod_stdSimplex`).

2. **Proposition 2 General SR Existence (`prop2_sr_exists`) &
   Proposition 1 General SR Existence (`prop1_sr_exists`)**:
   - Existence of a sequentially rational visit strategy `θ : VisitStrategy M` for ANY
     market `M` and ANY mechanism profile `mechs : Fin M.m → HierarchicalMech`, proved via
     binwise discretization, `nash_prod_stdSimplex`, Arzelà–Ascoli compactness of effective
     distributions, Lebesgue FTC for absolutely continuous functions, and integration by parts.
   - Corollary `prop1_sr_exists`: existence of an SR, potential-maximizing visit strategy for
     arbitrary standard auction reserves `r : Fin M.m → ℝ`.

3. **Definition 1 Stage-3 Priority-Order Vickrey Game → Equations (2)–(3)**:
   - Formalization of the finite `n`-buyer priority-order Vickrey mechanism (`ironedBid`,
     `exPostWin`, `exPostThreshold`, `exPostPay`) for any `HierarchicalMech`.
   - Weakly dominant strategy truthfulness (`priorityVickrey_DSIC`).
   - Interim expectation bridge (`priorityVickrey_interim_alloc_eq`,
     `priorityVickrey_interim_surplus_eq`, `priorityVickrey_interim_payment_eq`) recovering
     `alloc`, `surplus`, and `payment` from equations (2)–(3).
-/

open MeasureTheory Set Filter Topology
open scoped Classical

namespace AuctionCompetition

/-!
## Part 1: Sperner's Lemma, Brouwer's Fixed-Point Theorem, and Nash (1951)
-/

section SpernerBrouwerNash

/-- The standard `d`-simplex `Δ^d = {x ∈ ℝ^{d+1} | x_i ≥ 0, ∑ x_i = 1}`. -/
def stdSimplex (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Finite product of `K` standard `d`-simplices `Δ^d`. -/
def prodSimplex (K d : ℕ) : Set (Fin K → Fin (d + 1) → ℝ) :=
  {p | ∀ k, p k ∈ stdSimplex d}

private lemma continuousOn_sum_finset {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {s : Set α} (t : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isCompact_stdSimplex (d : ℕ) : IsCompact (stdSimplex d) := by
  have hsub : stdSimplex d ⊆ Set.pi Set.univ (fun _ : Fin (d + 1) => Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    have hle : x i ≤ ∑ j : Fin (d + 1), x j :=
      Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    linarith [hx.2]
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin (d + 1) => Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hclosed : IsClosed (stdSimplex d) := by
    have h1 : IsClosed {x : Fin (d + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      have : {x : Fin (d + 1) → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin (d + 1), {x | 0 ≤ x i} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hsum_cont : Continuous (fun x : Fin (d + 1) → ℝ => ∑ i : Fin (d + 1), x i) := by
      rw [← continuousOn_univ]
      exact continuousOn_sum_finset Finset.univ (fun i (x : Fin (d + 1) → ℝ) => x i)
        (fun i _ => (continuous_apply i).continuousOn)
    have h2 : IsClosed {x : Fin (d + 1) → ℝ | ∑ i : Fin (d + 1), x i = 1} :=
      isClosed_eq hsum_cont continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

lemma isCompact_prodSimplex (K d : ℕ) : IsCompact (prodSimplex K d) := by
  have heq : prodSimplex K d = Set.pi Set.univ (fun _ : Fin K => stdSimplex d) := by
    ext p; simp [prodSimplex]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_stdSimplex d

/-! ### Combinatorial Kuhn Triangulation and Sperner's Lemma -/

/-- A fixed-point-free involution on a finite set implies its cardinality is even. -/
private lemma even_card_of_invol {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α)
    (hf_mem : ∀ x ∈ S, f x ∈ S)
    (hf_invol : ∀ x ∈ S, f (f x) = x)
    (hf_ne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst hn; simp
    · let S' := (S.erase x).erase (f x)
      have hfx : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hf_ne x hx, hf_mem x hx⟩
      have hcard : S.card = S'.card + 2 := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx
        omega
      have hlt : S'.card < n := by omega
      have hS' : Even S'.card := ih S'.card hlt S'
        (fun y hy => by
          have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy2 : y ∈ S.erase x := (Finset.mem_erase.mp hy).2
          have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
          have hyS : y ∈ S := (Finset.mem_erase.mp hy2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hf_mem y hyS⟩⟩
          · intro h; apply hy3
            calc y = f (f y) := (hf_invol y hyS).symm
              _ = f (f x) := by rw [h]
              _ = x := hf_invol x hx
          · intro h; apply hy1
            calc y = f (f y) := (hf_invol y hyS).symm
              _ = f x := by rw [h])
        (fun y hy => hf_invol y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy => hf_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))) rfl
      rw [← hn, hcard]
      exact hS'.add even_two

/-- Door parity for a single coloring of `d + 2` vertices with `d + 2` colors:
the number of dropped indices leaving `{0, ..., d}` is odd iff `g` is bijective. -/
private lemma card_doors_mod_two {d : ℕ} (g : Fin (d + 2) → Fin (d + 2)) :
    (Finset.univ.filter fun j : Fin (d + 2) =>
      (Finset.univ.erase j).image g = Finset.univ.erase (Fin.last (d + 1))).card % 2 =
    if Function.Bijective g then 1 else 0 := by
  let D := Finset.univ.filter fun j : Fin (d + 2) =>
    (Finset.univ.erase j).image g = Finset.univ.erase (Fin.last (d + 1))
  change D.card % 2 = _
  by_cases hbij : Function.Bijective g
  · simp only [hbij, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := hbij.2 (Fin.last (d + 1))
    have hD : D = {j₀} := by
      ext j
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        by_contra hne
        have hmem : Fin.last (d + 1) ∈ (Finset.univ.erase j).image g := by
          rw [Finset.mem_image]
          exact ⟨j₀, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, hj₀⟩
        rw [hj] at hmem
        exact (Finset.notMem_erase _ _) hmem
      · rintro rfl
        ext c
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hk, rfl⟩
          intro heq
          exact hk (hbij.1 (heq.trans hj₀.symm))
        · intro hc
          obtain ⟨k, rfl⟩ := hbij.2 c
          exact ⟨k, fun h => hc (by rw [h, hj₀]), rfl⟩
    rw [hD, Finset.card_singleton]
  · simp only [hbij, ↓reduceIte]
    rcases D.eq_empty_or_nonempty with hD | ⟨j₁, hj₁⟩
    · rw [hD, Finset.card_empty]
    · have hj₁_eq : (Finset.univ.erase j₁).image g = Finset.univ.erase (Fin.last (d + 1)) :=
        (Finset.mem_filter.mp hj₁).2
      have hcard_eq : ((Finset.univ.erase j₁).image g).card = (Finset.univ.erase j₁).card := by
        rw [hj₁_eq, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_erase_of_mem (Finset.mem_univ _)]
      have hinj : Set.InjOn g (Finset.univ.erase j₁ : Set (Fin (d + 2))) :=
        Finset.injOn_of_card_image_eq hcard_eq
      have hgj₁_ne : g j₁ ≠ Fin.last (d + 1) := by
        intro hlast
        apply hbij
        have hsurj : Function.Surjective g := by
          intro c
          by_cases hc : c = Fin.last (d + 1)
          · exact ⟨j₁, hlast.trans hc.symm⟩
          · have hmem : c ∈ (Finset.univ.erase j₁).image g := by
              rw [hj₁_eq]; exact Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
            exact ⟨k, rfl⟩
        exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hgj₁_mem : g j₁ ∈ (Finset.univ.erase j₁).image g := by
        rw [hj₁_eq]; exact Finset.mem_erase.mpr ⟨hgj₁_ne, Finset.mem_univ _⟩
      obtain ⟨j₂, hj₂_mem, hgj₂⟩ := Finset.mem_image.mp hgj₁_mem
      have hj₂_ne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_mem).1
      have hD : D = {j₁, j₂} := by
        ext j
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hnot
          push Not at hnot
          have hj_in : j ∈ (Finset.univ.erase j₁ : Set (Fin (d + 2))) := by
            simp [hnot.1]
          have hgj_ne_last : g j ≠ Fin.last (d + 1) := by
            have hmem : g j ∈ (Finset.univ.erase j₁).image g :=
              Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩)
            rw [hj₁_eq] at hmem
            exact (Finset.mem_erase.mp hmem).1
          have hgj_mem : g j ∈ (Finset.univ.erase j).image g := by
            rw [hj]; exact Finset.mem_erase.mpr ⟨hgj_ne_last, Finset.mem_univ _⟩
          obtain ⟨k, hk_mem, hgk⟩ := Finset.mem_image.mp hgj_mem
          have hk_ne : k ≠ j := (Finset.mem_erase.mp hk_mem).1
          by_cases hkj₁ : k = j₁
          · subst hkj₁
            have : j₂ = j := hinj (by simp [hj₂_ne]) hj_in (hgj₂.trans hgk)
            exact hnot.2 this.symm
          · have : k = j := hinj (by simp [hkj₁]) hj_in hgk
            exact hk_ne this
        · rintro (hj1 | hj2)
          · rw [hj1]; exact hj₁_eq
          · rw [hj2, ← hj₁_eq]
            ext c
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨k, hk, rfl⟩
              by_cases hkj₁ : k = j₁
              · exact ⟨j₂, hj₂_ne, hgj₂.trans (congrArg g hkj₁.symm)⟩
              · exact ⟨k, hkj₁, rfl⟩
            · rintro ⟨k, hk, rfl⟩
              by_cases hkj₂ : k = j₂
              · exact ⟨j₁, hj₂_ne.symm, hgj₂.symm.trans (congrArg g hkj₂.symm)⟩
              · exact ⟨k, hkj₂, rfl⟩
      rw [hD, Finset.card_pair hj₂_ne.symm]

/-- Valid vertex in cumulative coordinates `{0 ≤ c_0 ≤ ... ≤ c_{d-1} ≤ N}`. -/
def IsValidVertex (d N : ℕ) (c : Fin d → ℕ) : Prop :=
  Monotone c ∧ ∀ i : Fin d, c i ≤ N

/-- Padded cumulative coordinate vector `(0, c_0, ..., c_{d-1}, N)`. -/
def padCoord (d N : ℕ) (c : Fin d → ℕ) (k : Fin (d + 2)) : ℕ :=
  if h0 : k.val = 0 then 0
  else if h : k.val ≤ d then c ⟨k.val - 1, by omega⟩
  else N

/-- Integer barycentric coordinates `x_i = padCoord (i + 1) - padCoord i` summing to `N`. -/
def kuhnBary (d N : ℕ) (c : Fin d → ℕ) (i : Fin (d + 1)) : ℕ :=
  padCoord d N c i.succ - padCoord d N c i.castSucc

lemma padCoord_zero (d N : ℕ) (c : Fin d → ℕ) : padCoord d N c 0 = 0 := by
  simp [padCoord]

lemma padCoord_last (d N : ℕ) (c : Fin d → ℕ) : padCoord d N c (Fin.last (d + 1)) = N := by
  simp [padCoord]

lemma padCoord_inner {d N : ℕ} (c : Fin d → ℕ) (i : Fin d) :
    padCoord d N c ⟨i.val + 1, by omega⟩ = c i := by
  have h2 : i.val + 1 ≤ d := by omega
  simp [padCoord, h2]

lemma padCoord_monotone {d N : ℕ} {c : Fin d → ℕ} (hc : IsValidVertex d N c) :
    Monotone (padCoord d N c) := by
  intro a b hab
  unfold padCoord
  split_ifs with ha0 ha ha' hb0 hb hb'
  all_goals try exact Nat.zero_le _
  all_goals try exact le_rfl
  all_goals try exact hc.2 _
  all_goals try (have : a.val ≤ b.val := hab; omega)
  exact hc.1 (show (⟨a.val - 1, by omega⟩ : Fin d) ≤ ⟨b.val - 1, by omega⟩ by
    change a.val - 1 ≤ b.val - 1; have : a.val ≤ b.val := hab; omega)

private lemma sum_nat_sub_telescope {n : ℕ} (f : Fin (n + 1) → ℕ) (hf : Monotone f) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hmono' : Monotone (fun j : Fin (k + 1) => f j.castSucc) :=
      fun a b hab => hf (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hih := ih (fun j : Fin (k + 1) => f j.castSucc) hmono'
    have hcast : ∀ i : Fin k, f i.castSucc.succ - f i.castSucc.castSucc =
        f i.succ.castSucc - f i.castSucc.castSucc := fun i => rfl
    simp_rw [hcast]
    rw [hih]
    have h1 : f 0 ≤ f (Fin.last k).castSucc := hf (Fin.zero_le _)
    have h2 : f (Fin.last k).castSucc ≤ f (Fin.last (k + 1)) :=
      hf (Fin.le_last _)
    change (f (Fin.last k).castSucc - f 0) + (f (Fin.last (k + 1)) - f (Fin.last k).castSucc) =
      f (Fin.last (k + 1)) - f 0
    omega

lemma sum_kuhnBary {d N : ℕ} {c : Fin d → ℕ} (hc : IsValidVertex d N c) :
    ∑ i : Fin (d + 1), kuhnBary d N c i = N := by
  unfold kuhnBary
  rw [sum_nat_sub_telescope (padCoord d N c) (padCoord_monotone hc),
      padCoord_last, padCoord_zero, Nat.sub_zero]

lemma kuhnBary_snoc_last {d N : ℕ} (c : Fin d → ℕ) :
    kuhnBary (d + 1) N (Fin.snoc c N) (Fin.last (d + 1)) = 0 := by
  unfold kuhnBary padCoord
  simp [Fin.snoc]

lemma kuhnBary_snoc_castSucc {d N : ℕ} (c : Fin d → ℕ) (i : Fin (d + 1)) :
    kuhnBary (d + 1) N (Fin.snoc c N) i.castSucc = kuhnBary d N c i := by
  unfold kuhnBary
  have hL : padCoord (d + 1) N (Fin.snoc c N) i.castSucc.castSucc =
      padCoord d N c i.castSucc := by
    unfold padCoord
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hd : i.val ≤ d
      · have hd1 : i.val ≤ d + 1 := by omega
        have hlt : i.val - 1 < d := by omega
        simp [h0, hd, hd1, Fin.snoc, hlt]
      · have hi_eq : i.val = d + 1 := by have := i.isLt; omega
        omega
  have hR : padCoord (d + 1) N (Fin.snoc c N) i.castSucc.succ =
      padCoord d N c i.succ := by
    unfold padCoord
    have hle1 : i.val + 1 ≤ d + 1 := by have := i.isLt; omega
    by_cases hid : i.val + 1 ≤ d
    · have hlt : i.val < d := by omega
      simp [hle1, hid, Fin.snoc, hlt]; rfl
    · have heq : ¬ i.val < d := by omega
      simp [hle1, hid, Fin.snoc, heq]
  rw [hL, hR]

/-- The `k`-th vertex of Kuhn simplex `(v, π)`. -/
def kuhnVertex {d : ℕ} (v : Fin d → ℕ) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) : Fin d → ℕ :=
  fun i => v i + if (π.symm i).val < k.val then 1 else 0

/-- Validity of a Kuhn simplex `(v, π)` inside the `N`-subdivided `d`-simplex. -/
def IsValidSimplex (d N : ℕ) (v : Fin d → ℕ) (π : Equiv.Perm (Fin d)) : Prop :=
  (∀ i : Fin d, v i < N) ∧
  Monotone v ∧
  (∀ i j : Fin d, i < j → v i = v j → π.symm j < π.symm i)

lemma isValidVertex_kuhnVertex {d N : ℕ} {v : Fin d → ℕ} {π : Equiv.Perm (Fin d)}
    (hσ : IsValidSimplex d N v π) (k : Fin (d + 1)) :
    IsValidVertex d N (kuhnVertex v π k) := by
  constructor
  · intro i j hij
    unfold kuhnVertex
    rcases lt_or_eq_of_le (hσ.2.1 hij) with hlt | heq
    · split_ifs <;> omega
    · by_cases heqij : i = j
      · subst heqij; exact le_rfl
      · have hord := hσ.2.2 i j (lt_of_le_of_ne hij heqij) heq
        have hval : (π.symm j).val < (π.symm i).val := hord
        split_ifs <;> omega
  · intro i
    unfold kuhnVertex
    have := hσ.1 i
    split_ifs <;> omega

/-- Finite subtype of valid Kuhn `d`-simplices at mesh `N`. -/
abbrev KuhnSimplex (d N : ℕ) :=
  { σ : (Fin d → Fin N) × Equiv.Perm (Fin d) //
    IsValidSimplex d N (fun i => (σ.1 i).val) σ.2 }

/-- A Sperner coloring of the `N`-subdivided `d`-simplex:
every valid vertex receives a color `i` whose `i`-th barycentric coordinate is strictly positive. -/
def IsSpernerColoring (d N : ℕ) (col : (Fin d → ℕ) → Fin (d + 1)) : Prop :=
  ∀ c, IsValidVertex d N c → 0 < kuhnBary d N c (col c)

/-- A Kuhn simplex is panchromatic under `col` if its `d + 1` vertices receive all `d + 1` colors. -/
def IsPanchromatic {d N : ℕ} (col : (Fin d → ℕ) → Fin (d + 1)) (σ : KuhnSimplex d N) : Prop :=
  Function.Bijective (fun k : Fin (d + 1) => col (kuhnVertex (fun i => (σ.1.1 i).val) σ.1.2 k))

/-- Cyclic left shift on `Fin (d + 1)`: `k ↦ k + 1 mod (d + 1)`. -/
private def finCycleLeft (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun k := if h : k.val + 1 < d + 1 then ⟨k.val + 1, h⟩ else 0
  invFun k := if k.val = 0 then Fin.last d else ⟨k.val - 1, by omega⟩
  left_inv k := by
    ext
    dsimp only
    by_cases h : k.val + 1 < d + 1
    · simp [h]
    · have hk : k.val = d := by omega
      simp [hk]
  right_inv k := by
    ext
    dsimp only
    by_cases h : k.val = 0
    · simp [h]
    · have hlt : k.val - 1 + 1 < d + 1 := by omega
      simp [h, hlt]; omega

private lemma finCycleLeft_apply_lt {d : ℕ} {k : Fin (d + 1)} (hk : k.val < d) :
    (finCycleLeft d k).val = k.val + 1 := by
  simp [finCycleLeft, hk]

private lemma finCycleLeft_last (d : ℕ) :
    finCycleLeft d (Fin.last d) = 0 := by
  simp [finCycleLeft]

private lemma finCycleLeft_symm_zero (d : ℕ) :
    (finCycleLeft d).symm 0 = Fin.last d := by
  simp [finCycleLeft]

private lemma finCycleLeft_symm_pos {d : ℕ} {k : Fin (d + 1)} (hk : 0 < k.val) :
    ((finCycleLeft d).symm k).val = k.val - 1 := by
  have hne : k ≠ 0 := Fin.ne_of_val_ne (show k.val ≠ (0 : Fin (d + 1)).val by rw [Fin.val_zero]; omega)
  simp [finCycleLeft, hne]

/-- Base-coordinate shift of `v` by `+e_a`. -/
private def addUnit {d : ℕ} (v : Fin d → ℕ) (a : Fin d) : Fin d → ℕ :=
  fun i => if i = a then v i + 1 else v i

/-- Base-coordinate shift of `v` by `-e_a`. -/
private def subUnit {d : ℕ} (v : Fin d → ℕ) (a : Fin d) : Fin d → ℕ :=
  fun i => if i = a then v i - 1 else v i

/-- A pair `(σ, j)` is a **door** if dropping vertex `j` leaves all colors `{0, ..., d}`. -/
private def IsDoor {d N : ℕ} (col : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (σ : KuhnSimplex (d + 1) N) (j : Fin (d + 2)) : Prop :=
  (Finset.univ.erase j).image
      (fun k => col (kuhnVertex (fun i => (σ.1.1 i).val) σ.1.2 k)) =
    Finset.univ.erase (Fin.last (d + 1))

/-- A pair `(σ, j)` is a **top-boundary** pair when `j = 0`, `π(0) = last d`, and `v(last d) = N - 1`. -/
private def IsTopBoundary {d N : ℕ} (σ : KuhnSimplex (d + 1) N) (j : Fin (d + 2)) : Prop :=
  j = 0 ∧ σ.1.2 0 = Fin.last d ∧ (σ.1.1 (Fin.last d)).val + 1 = N

/-- Raw pivot map on `((v, π), j)` for Kuhn `(d+1)`-simplices. -/
private def rawPivot {d : ℕ} (v : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1)))
    (j : Fin (d + 2)) : (Fin (d + 1) → ℕ) × Equiv.Perm (Fin (d + 1)) × Fin (d + 2) :=
  if h0 : j.val = 0 then
    (addUnit v (π 0), (finCycleLeft d).trans π, Fin.last (d + 1))
  else if hl : j.val = d + 1 then
    (subUnit v (π (Fin.last d)), (finCycleLeft d).symm.trans π, 0)
  else
    let a : Fin (d + 1) := ⟨j.val - 1, by omega⟩
    let b : Fin (d + 1) := ⟨j.val, by omega⟩
    (v, (Equiv.swap a b).trans π, j)

/-- Case 1 (interior `0 < j < d + 1`) vertex preservation and boundary exclusion for doors. -/
private lemma rawPivot_interior_verts {d : ℕ} (v : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1)))
    (j : Fin (d + 2)) (_hj0 : j.val ≠ 0) (hjl : j.val ≠ d + 1) :
    let a : Fin (d + 1) := ⟨j.val - 1, by omega⟩
    let b : Fin (d + 1) := ⟨j.val, by omega⟩
    let π' := (Equiv.swap a b).trans π
    ∀ k : Fin (d + 2), k ≠ j → kuhnVertex v π' k = kuhnVertex v π k := by
  intro a b π' k hkj
  funext i
  unfold kuhnVertex
  congr 1
  have hsymm : π'.symm i = Equiv.swap a b (π.symm i) := by
    simp [π']
  rw [hsymm]
  have hiff : (Equiv.swap a b (π.symm i)).val < k.val ↔ (π.symm i).val < k.val := by
    have hk_ne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    by_cases ha : π.symm i = a
    · rw [ha, Equiv.swap_apply_left]
      change j.val < k.val ↔ j.val - 1 < k.val
      omega
    · by_cases hb : π.symm i = b
      · rw [hb, Equiv.swap_apply_right]
        change j.val - 1 < k.val ↔ j.val < k.val
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  simp [hiff]

private lemma rawPivot_interior_valid_of_door {d N : ℕ}
    {col : (Fin (d + 1) → ℕ) → Fin (d + 2)} (hcol : IsSpernerColoring (d + 1) N col)
    (σ : KuhnSimplex (d + 1) N) (j : Fin (d + 2))
    (_hj0 : j.val ≠ 0) (hjl : j.val ≠ d + 1) (hdoor : IsDoor col σ j) :
    let v := fun i => (σ.1.1 i).val
    let π := σ.1.2
    let a : Fin (d + 1) := ⟨j.val - 1, by omega⟩
    let b : Fin (d + 1) := ⟨j.val, by omega⟩
    IsValidSimplex (d + 1) N v ((Equiv.swap a b).trans π) := by
  intro v π a b
  set π' := (Equiv.swap a b).trans π
  have hσ := σ.2
  refine ⟨hσ.1, hσ.2.1, fun i₁ i₂ hlt heq => ?_⟩
  have hord : π.symm i₂ < π.symm i₁ := hσ.2.2 i₁ i₂ hlt heq
  have hsymm1 : π'.symm i₁ = Equiv.swap a b (π.symm i₁) := by simp [π']
  have hsymm2 : π'.symm i₂ = Equiv.swap a b (π.symm i₂) := by simp [π']
  rw [hsymm1, hsymm2]
  by_contra hnot
  -- The only way `swap a b` reverses `π.symm i₂ < π.symm i₁` is `π.symm i₂ = a` and `π.symm i₁ = b`.
  have hcases : π.symm i₂ = a ∧ π.symm i₁ = b := by
    by_cases h2a : π.symm i₂ = a
    · by_cases h1b : π.symm i₁ = b
      · exact ⟨h2a, h1b⟩
      · have h1a : π.symm i₁ ≠ a := by intro h; rw [h2a, h] at hord; exact lt_irrefl _ hord
        rw [h2a, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1a h1b] at hnot
        have hne_b : (π.symm i₁).val ≠ j.val := fun h => h1b (Fin.ext h)
        have hord' : j.val - 1 < (π.symm i₁).val := by
          have : a.val < (π.symm i₁).val := by rw [← h2a]; exact hord
          exact this
        exact False.elim (hnot (show b < π.symm i₁ by change j.val < (π.symm i₁).val; omega))
    · by_cases h2b : π.symm i₂ = b
      · have h1a : π.symm i₁ ≠ a := by
          intro h
          have : b < a := h2b ▸ h ▸ hord
          change j.val < j.val - 1 at this; omega
        have h1b : π.symm i₁ ≠ b := by intro h; rw [h2b, h] at hord; exact lt_irrefl _ hord
        rw [h2b, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1a h1b] at hnot
        have hord' : j.val < (π.symm i₁).val := by
          have : b.val < (π.symm i₁).val := by rw [← h2b]; exact hord
          exact this
        exact False.elim (hnot (show a < π.symm i₁ by change j.val - 1 < (π.symm i₁).val; omega))
      · rw [Equiv.swap_apply_of_ne_of_ne h2a h2b] at hnot
        by_cases h1a : π.symm i₁ = a
        · rw [h1a, Equiv.swap_apply_left] at hnot
          have hord' : (π.symm i₂).val < j.val - 1 := by
            have : (π.symm i₂).val < a.val := by rw [← h1a]; exact hord
            exact this
          exact False.elim (hnot (show π.symm i₂ < b by change (π.symm i₂).val < j.val; omega))
        · by_cases h1b : π.symm i₁ = b
          · rw [h1b, Equiv.swap_apply_right] at hnot
            have hne_a : (π.symm i₂).val ≠ j.val - 1 := fun h => h2a (Fin.ext h)
            have hord' : (π.symm i₂).val < j.val := by
              have : (π.symm i₂).val < b.val := by rw [← h1b]; exact hord
              exact this
            exact False.elim (hnot (show π.symm i₂ < a by change (π.symm i₂).val < j.val - 1; omega))
          · rw [Equiv.swap_apply_of_ne_of_ne h1a h1b] at hnot
            exact False.elim (hnot hord)
  -- Since `v` is monotone and `v i₁ = v i₂`, we must have `i₂.val = i₁.val + 1` (else intermediate
  -- coordinate `i_mid` would have `a = π⁻¹(i₂) < π⁻¹(i_mid) < π⁻¹(i₁) = b`, impossible!).
  have hadj : i₂.val = i₁.val + 1 := by
    by_contra hne
    have hlt' : i₁.val < i₂.val := hlt
    let im : Fin (d + 1) := ⟨i₁.val + 1, by omega⟩
    have h1m : i₁ < im := by change i₁.val < i₁.val + 1; omega
    have hm2 : im < i₂ := by change i₁.val + 1 < i₂.val; omega
    have hvm : v im = v i₁ := le_antisymm
      (heq ▸ hσ.2.1 hm2.le) (hσ.2.1 h1m.le)
    have hord1 : π.symm im < π.symm i₁ := hσ.2.2 i₁ im h1m hvm.symm
    have hord2 : π.symm i₂ < π.symm im := hσ.2.2 im i₂ hm2 (hvm.trans heq)
    rw [hcases.1] at hord2; rw [hcases.2] at hord1
    change j.val - 1 < (π.symm im).val at hord2
    change (π.symm im).val < j.val at hord1
    omega
  -- Now color `c₀ = ⟨i₂.val, _⟩` (which is `< d + 1`, hence in `univ.erase (Fin.last (d + 1))`)
  -- is missing from the facet `univ.erase j`, contradicting `hdoor`!
  let c₀ : Fin (d + 2) := ⟨i₂.val, by omega⟩
  have hc₀_mem : c₀ ∈ Finset.univ.erase (Fin.last (d + 1)) := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq_last
    have : i₂.val = d + 1 := congrArg Fin.val heq_last
    omega
  rw [← hdoor] at hc₀_mem
  obtain ⟨k, hk_mem, hcolk⟩ := Finset.mem_image.mp hc₀_mem
  have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem).1
  have hpos := hcol (kuhnVertex v π k) (isValidVertex_kuhnVertex hσ k)
  rw [hcolk] at hpos
  -- Compute `kuhnBary (d + 1) N (kuhnVertex v π k) c₀ = 0`:
  have hzero : kuhnBary (d + 1) N (kuhnVertex v π k) c₀ = 0 := by
    unfold kuhnBary
    have hsucc : c₀.succ = ⟨i₂.val + 1, by omega⟩ := rfl
    have hcast : c₀.castSucc = ⟨i₁.val + 1, by omega⟩ := by ext; change i₂.val = i₁.val + 1; exact hadj
    rw [hsucc, hcast, padCoord_inner, padCoord_inner]
    unfold kuhnVertex
    rw [hcases.1, hcases.2, heq]
    have hk_ne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    have hiff : (a.val < k.val) ↔ (b.val < k.val) := by
      change j.val - 1 < k.val ↔ j.val < k.val; omega
    simp [hiff]
  omega

/-- Case 2 (`j = 0`) vertex shift: vertices `0..d` of shifted simplex equal vertices `1..(d+1)` of `σ`. -/
private lemma rawPivot_zero_verts {d : ℕ} (v : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 1)) :
    kuhnVertex (addUnit v (π 0)) ((finCycleLeft d).trans π) k.castSucc =
      kuhnVertex v π k.succ := by
  funext i
  unfold kuhnVertex addUnit
  by_cases hi : i = π 0
  · subst hi
    simp only [↓reduceIte, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      finCycleLeft_symm_zero, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
    have h1 : ¬ d < k.val := by omega
    simp [h1]
  · simp only [hi, ↓reduceIte, Equiv.symm_trans_apply, Fin.val_castSucc, Fin.val_succ]
    have hpos : 0 < (π.symm i).val := by
      by_contra h0
      have : π.symm i = 0 := Fin.ext (show (π.symm i).val = 0 by omega)
      exact hi ((Equiv.symm_apply_eq π).mp this)
    have hsymm_val := finCycleLeft_symm_pos hpos
    have hiff : ((finCycleLeft d).symm (π.symm i)).val < k.val ↔ (π.symm i).val < k.val + 1 := by
      rw [hsymm_val]; omega
    simp [hiff]

private lemma rawPivot_zero_valid {d N : ℕ} (σ : KuhnSimplex (d + 1) N)
    (hnotTop : ¬ IsTopBoundary σ 0) :
    IsValidSimplex (d + 1) N (addUnit (fun i => (σ.1.1 i).val) (σ.1.2 0))
      ((finCycleLeft d).trans σ.1.2) := by
  set v : Fin (d + 1) → ℕ := fun i => (σ.1.1 i).val
  set π := σ.1.2
  have hσ : IsValidSimplex (d + 1) N v π := σ.2
  have hltN : ∀ i, addUnit v (π 0) i < N := by
    intro i
    unfold addUnit
    split_ifs with hi
    · subst hi
      by_cases hlast : π 0 = Fin.last d
      · have hne : v (Fin.last d) + 1 ≠ N := fun heq => hnotTop ⟨rfl, hlast, heq⟩
        have hlt := hσ.1 (Fin.last d)
        rw [hlast]; omega
      · have hlt_idx : π 0 < Fin.last d := lt_of_le_of_ne (Fin.le_last _) hlast
        have hle := hσ.2.1 hlt_idx.le
        have hne_val : v (π 0) ≠ v (Fin.last d) := by
          intro heq
          have hord := hσ.2.2 (π 0) (Fin.last d) hlt_idx heq
          rw [Equiv.symm_apply_apply] at hord
          exact Nat.not_lt_zero _ hord
        have hlast_lt := hσ.1 (Fin.last d)
        omega
    · exact hσ.1 i
  have hmono : Monotone (addUnit v (π 0)) := by
    have hv1 := (isValidVertex_kuhnVertex hσ ⟨1, by omega⟩).1
    have heq1 : addUnit v (π 0) = kuhnVertex v π ⟨1, by omega⟩ := by
      funext i
      unfold addUnit kuhnVertex
      by_cases hi : i = π 0
      · subst hi; simp
      · have hne0 : (π.symm i).val ≠ 0 := by
          intro h0; exact hi ((Equiv.symm_apply_eq π).mp (Fin.ext (show (π.symm i).val = 0 from h0)))
        have hnotlt : ¬ (π.symm i).val < 1 := by omega
        simp [hi, hnotlt]
    rwa [heq1]
  refine ⟨hltN, hmono, fun i₁ i₂ hlt heq => ?_⟩
  simp only [Equiv.symm_trans_apply]
  by_cases h1 : i₁ = π 0
  · subst h1
    have h2 : i₂ ≠ π 0 := ne_of_gt hlt
    have hpos2 : 0 < (π.symm i₂).val := by
      by_contra h0
      exact h2 ((Equiv.symm_apply_eq π).mp (Fin.ext (show (π.symm i₂).val = 0 by omega)))
    simp only [Equiv.symm_apply_apply, finCycleLeft_symm_zero]
    change ((finCycleLeft d).symm (π.symm i₂)).val < d
    rw [finCycleLeft_symm_pos hpos2]
    have := (π.symm i₂).isLt; omega
  · by_cases h2 : i₂ = π 0
    · subst h2
      have heq' : v i₁ = v (π 0) + 1 := by simpa [addUnit, h1] using heq
      have hle := hσ.2.1 hlt.le
      omega
    · have heq' : v i₁ = v i₂ := by simpa [addUnit, h1, h2] using heq
      have hpos1 : 0 < (π.symm i₁).val := by
        by_contra h0
        exact h1 ((Equiv.symm_apply_eq π).mp (Fin.ext (show (π.symm i₁).val = 0 by omega)))
      have hpos2 : 0 < (π.symm i₂).val := by
        by_contra h0
        exact h2 ((Equiv.symm_apply_eq π).mp (Fin.ext (show (π.symm i₂).val = 0 by omega)))
      have hord := hσ.2.2 i₁ i₂ hlt heq'
      change ((finCycleLeft d).symm (π.symm i₂)).val < ((finCycleLeft d).symm (π.symm i₁)).val
      rw [finCycleLeft_symm_pos hpos2, finCycleLeft_symm_pos hpos1]
      have : (π.symm i₂).val < (π.symm i₁).val := hord
      omega

/-- Case 3 (`j = last (d + 1)`) validity when `(σ, last)` is a door. -/
private lemma rawPivot_last_pos_of_door {d N : ℕ}
    {col : (Fin (d + 1) → ℕ) → Fin (d + 2)} (hcol : IsSpernerColoring (d + 1) N col)
    (σ : KuhnSimplex (d + 1) N) (hdoor : IsDoor col σ (Fin.last (d + 1))) :
    0 < (σ.1.1 (σ.1.2 (Fin.last d))).val := by
  set v : Fin (d + 1) → ℕ := fun i => (σ.1.1 i).val
  set π := σ.1.2
  have hσ : IsValidSimplex (d + 1) N v π := σ.2
  by_contra h0
  have hv0 : v (π (Fin.last d)) = 0 := Nat.eq_zero_of_not_pos h0
  have hpi0 : π (Fin.last d) = 0 := by
    by_contra hne
    have hlt0 : (0 : Fin (d + 1)) < π (Fin.last d) := Fin.pos_of_ne_zero hne
    have hle := hσ.2.1 hlt0.le
    have heq0 : v 0 = v (π (Fin.last d)) := by omega
    have hord := hσ.2.2 0 (π (Fin.last d)) hlt0 heq0
    rw [Equiv.symm_apply_apply] at hord
    exact not_lt_of_ge (Fin.le_last _) hord
  have h0_mem : (0 : Fin (d + 2)) ∈ Finset.univ.erase (Fin.last (d + 1)) := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq; have := congrArg Fin.val heq; simp at this
  rw [← hdoor] at h0_mem
  obtain ⟨k, hk_mem, hcolk⟩ := Finset.mem_image.mp h0_mem
  have hkl : k ≠ Fin.last (d + 1) := (Finset.mem_erase.mp hk_mem).1
  have hpos := hcol (kuhnVertex v π k) (isValidVertex_kuhnVertex hσ k)
  rw [hcolk] at hpos
  have hzero : kuhnBary (d + 1) N (kuhnVertex v π k) 0 = 0 := by
    unfold kuhnBary
    have h1 : padCoord (d + 1) N (kuhnVertex v π k) (0 : Fin (d + 2)).castSucc = 0 :=
      padCoord_zero _ _ _
    have h2 : padCoord (d + 1) N (kuhnVertex v π k) (0 : Fin (d + 2)).succ = kuhnVertex v π k 0 :=
      padCoord_inner _ 0
    rw [h1, h2, Nat.sub_zero]
    unfold kuhnVertex
    have hsymm0 : π.symm 0 = Fin.last d := by rw [← hpi0, Equiv.symm_apply_apply]
    rw [hsymm0]
    have hkl' : k.val ≤ d := by
      have : k.val ≠ d + 1 := fun h => hkl (Fin.ext (show k.val = (Fin.last (d + 1)).val by simp [h]))
      have := k.isLt; omega
    have hv0' : v 0 = 0 := by rwa [hpi0] at hv0
    simp only [Fin.val_last, hv0', zero_add, ite_eq_right_iff]
    omega
  omega

private lemma rawPivot_last_valid {d N : ℕ} (σ : KuhnSimplex (d + 1) N)
    (hpos : 0 < (σ.1.1 (σ.1.2 (Fin.last d))).val) :
    IsValidSimplex (d + 1) N (subUnit (fun i => (σ.1.1 i).val) (σ.1.2 (Fin.last d)))
      ((finCycleLeft d).symm.trans σ.1.2) := by
  set v : Fin (d + 1) → ℕ := fun i => (σ.1.1 i).val
  set π := σ.1.2
  have hσ : IsValidSimplex (d + 1) N v π := σ.2
  have hpos' : 0 < v (π (Fin.last d)) := hpos
  have hltN : ∀ i, subUnit v (π (Fin.last d)) i < N := by
    intro i; unfold subUnit; have := hσ.1 i; split_ifs <;> omega
  have hmono : Monotone (subUnit v (π (Fin.last d))) := by
    intro i₁ i₂ hij
    unfold subUnit
    by_cases h1 : i₁ = π (Fin.last d)
    · subst h1
      simp only [↓reduceIte]
      split_ifs with h2
      · subst h2; exact le_rfl
      · have := hσ.2.1 hij; omega
    · by_cases h2 : i₂ = π (Fin.last d)
      · simp only [h1, h2, ↓reduceIte]
        have hlt : i₁ < π (Fin.last d) := lt_of_le_of_ne (h2 ▸ hij) h1
        have hle := hσ.2.1 hlt.le
        have hne : v i₁ ≠ v (π (Fin.last d)) := by
          intro heq
          have hord := hσ.2.2 i₁ (π (Fin.last d)) hlt heq
          rw [Equiv.symm_apply_apply] at hord
          have hle' : π.symm i₁ ≤ Fin.last d := Fin.le_last _
          exact absurd hord (not_lt_of_ge hle')
        omega
      · simp only [h1, h2, ↓reduceIte]; exact hσ.2.1 hij
  refine ⟨hltN, hmono, fun i₁ i₂ hlt heq => ?_⟩
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
  by_cases h1 : i₁ = π (Fin.last d)
  · subst h1
    have h2 : i₂ ≠ π (Fin.last d) := ne_of_gt hlt
    have heq' : v (π (Fin.last d)) - 1 = v i₂ := by simpa [subUnit, h2] using heq
    have hle := hσ.2.1 hlt.le
    omega
  · by_cases h2 : i₂ = π (Fin.last d)
    · subst h2
      rw [Equiv.symm_apply_apply, finCycleLeft_last]
      have hlt_d : (π.symm i₁).val < d := by
        have hne : π.symm i₁ ≠ Fin.last d := fun h => h1 ((Equiv.symm_apply_eq π).mp h)
        have : (π.symm i₁).val ≠ d := fun h => hne (Fin.ext (show (π.symm i₁).val = (Fin.last d).val by simp [h]))
        have := (π.symm i₁).isLt; omega
      change (0 : Fin (d + 1)).val < (finCycleLeft d (π.symm i₁)).val
      rw [finCycleLeft_apply_lt hlt_d]; simp
    · have heq' : v i₁ = v i₂ := by simpa [subUnit, h1, h2] using heq
      have hlt1 : (π.symm i₁).val < d := by
        have hne : π.symm i₁ ≠ Fin.last d := fun h => h1 ((Equiv.symm_apply_eq π).mp h)
        have : (π.symm i₁).val ≠ d := fun h => hne (Fin.ext (show (π.symm i₁).val = (Fin.last d).val by simp [h]))
        have := (π.symm i₁).isLt; omega
      have hlt2 : (π.symm i₂).val < d := by
        have hne : π.symm i₂ ≠ Fin.last d := fun h => h2 ((Equiv.symm_apply_eq π).mp h)
        have : (π.symm i₂).val ≠ d := fun h => hne (Fin.ext (show (π.symm i₂).val = (Fin.last d).val by simp [h]))
        have := (π.symm i₂).isLt; omega
      have hord := hσ.2.2 i₁ i₂ hlt heq'
      change (finCycleLeft d (π.symm i₂)).val < (finCycleLeft d (π.symm i₁)).val
      rw [finCycleLeft_apply_lt hlt2, finCycleLeft_apply_lt hlt1]
      have : (π.symm i₂).val < (π.symm i₁).val := hord
      omega

/-- Helper: vertices of `(subUnit v (π last), rotRight π)` at `k.succ` match `(v, π)` at `k.castSucc`. -/
private lemma rawPivot_last_verts {d : ℕ} (v : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1)))
    (hpos : 0 < v (π (Fin.last d))) (k : Fin (d + 1)) :
    kuhnVertex (subUnit v (π (Fin.last d))) ((finCycleLeft d).symm.trans π) k.succ =
      kuhnVertex v π k.castSucc := by
  have h1 := rawPivot_zero_verts (subUnit v (π (Fin.last d))) ((finCycleLeft d).symm.trans π) k
  have hrot : (finCycleLeft d).trans ((finCycleLeft d).symm.trans π) = π := by
    ext x; simp
  have hadd : addUnit (subUnit v (π (Fin.last d))) (((finCycleLeft d).symm.trans π) 0) = v := by
    funext i
    simp only [Equiv.trans_apply, finCycleLeft_symm_zero, addUnit, subUnit]
    split_ifs with hi
    · subst hi; omega
    · rfl
  rw [hrot, hadd] at h1
  exact h1.symm

/-- Bijection between top-boundary `(d+1)`-simplices and `d`-simplices. -/
private def restrictPermLast {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (h0 : π 0 = Fin.last d) :
    Equiv.Perm (Fin d) where
  toFun k := ⟨(π k.succ).val, by
    have hne : π k.succ ≠ Fin.last d := by
      rw [← h0]; intro h; exact Fin.succ_ne_zero k (π.injective h)
    have : (π k.succ).val ≠ d := fun h => hne (Fin.ext h)
    omega⟩
  invFun i := ⟨(π.symm i.castSucc).val - 1, by
    have hne : π.symm i.castSucc ≠ 0 := by
      intro h
      have := (Equiv.symm_apply_eq π).mp h
      rw [h0] at this
      have : i.val = d := congrArg Fin.val this
      omega
    have : (π.symm i.castSucc).val ≠ 0 := fun h => hne (Fin.ext h)
    omega⟩
  left_inv k := by
    ext
    dsimp only
    have hcast : (⟨(π k.succ).val, by
      have hne : π k.succ ≠ Fin.last d := by
        rw [← h0]; intro h; exact Fin.succ_ne_zero k (π.injective h)
      have : (π k.succ).val ≠ d := fun h => hne (Fin.ext h)
      omega⟩ : Fin d).castSucc = π k.succ := Fin.ext rfl
    rw [hcast, Equiv.symm_apply_apply]
    simp
  right_inv i := by
    ext
    dsimp only
    have hpos : 0 < (π.symm i.castSucc).val := by
      by_contra h
      have hzero : π.symm i.castSucc = 0 := Fin.ext (show (π.symm i.castSucc).val = 0 by omega)
      have := (Equiv.symm_apply_eq π).mp hzero
      rw [h0] at this
      have : i.val = d := congrArg Fin.val this
      omega
    have hsucc : (⟨(π.symm i.castSucc).val - 1, by omega⟩ : Fin d).succ = π.symm i.castSucc := by
      ext; simp; omega
    rw [hsucc, Equiv.apply_symm_apply]
    rfl

private def extendPermLast {d : ℕ} (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun k := if h : k.val = 0 then Fin.last d else (π ⟨k.val - 1, by omega⟩).castSucc
  invFun i := if h : i.val = d then 0 else (π.symm ⟨i.val, by omega⟩).succ
  left_inv k := by
    ext
    dsimp only
    by_cases h : k.val = 0
    · simp [h]
    · have hne : (π ⟨k.val - 1, by omega⟩).val ≠ d := by omega
      simp [h, hne]
      omega
  right_inv i := by
    ext
    dsimp only
    by_cases h : i.val = d
    · simp [h]
    · simp [h]

/-- **Sperner's Lemma (Odd Count)**: Every Sperner coloring of the Kuhn triangulation of `Δ^d`
at mesh `N ≥ 1` has an odd number of panchromatic `d`-simplices. -/
theorem sperner_lemma_odd (d N : ℕ) (hN : 1 ≤ N)
    (col : (Fin d → ℕ) → Fin (d + 1)) (hcol : IsSpernerColoring d N col) :
    Odd (Finset.univ.filter (IsPanchromatic (N := N) col)).card := by
  induction d with
  | zero =>
    have hcard : (Finset.univ.filter (IsPanchromatic (N := N) col)).card = 1 := by
      have huniv : Finset.univ.filter (IsPanchromatic (N := N) col) = Finset.univ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨fun a b _ => Fin.ext (by omega), fun y => ⟨0, Fin.ext (by omega)⟩⟩
      rw [huniv]
      have huniq : Unique (KuhnSimplex 0 N) :=
        { default := ⟨(Fin.elim0, 1), ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
          uniq := fun ⟨⟨v, π⟩, _⟩ => by
            ext i
            · exact i.elim0
            · exact i.elim0 }
      exact Fintype.card_unique
    rw [hcard]
    exact odd_one
  | succ d ih =>
    -- Helper: `Fin.snoc c N` is a valid vertex in `d + 1` whenever `c` is valid in `d`.
    have hsnoc_valid : ∀ c, IsValidVertex d N c → IsValidVertex (d + 1) N (Fin.snoc c N) := by
      intro c hc
      constructor
      · intro i j hij
        by_cases hj : j.val < d
        · have hi : i.val < d := lt_of_le_of_lt hij hj
          simp only [Fin.snoc, hi, hj, ↓reduceDIte, cast_eq]
          exact hc.1 (show (⟨i.val, hi⟩ : Fin d) ≤ ⟨j.val, hj⟩ from hij)
        · have hjeq : j = Fin.last d := Fin.ext (by simp; have := j.isLt; omega)
          subst hjeq
          by_cases hi : i.val < d
          · simp only [Fin.snoc, hi, ↓reduceDIte, cast_eq, Fin.val_last, lt_self_iff_false]
            exact hc.2 ⟨i.val, hi⟩
          · have hieq : i = Fin.last d := Fin.ext (by simp; have := i.isLt; omega)
            subst hieq; exact le_rfl
      · intro i
        by_cases hi : i.val < d
        · simp only [Fin.snoc, hi, ↓reduceDIte, cast_eq]; exact hc.2 ⟨i.val, hi⟩
        · have hieq : i = Fin.last d := Fin.ext (by simp; have := i.isLt; omega)
          subst hieq; simp [Fin.snoc]
    -- Restricted Sperner coloring on the top face `c(last d) = N`
    let colFace : (Fin d → ℕ) → Fin (d + 1) := fun c =>
      let y := col (Fin.snoc c N)
      if h : y.val < d + 1 then ⟨y.val, h⟩ else 0
    have hcolFace_eq : ∀ c, IsValidVertex d N c →
        (colFace c).castSucc = col (Fin.snoc c N) := by
      intro c hc
      have hpos := hcol (Fin.snoc c N) (hsnoc_valid c hc)
      have hne : col (Fin.snoc c N) ≠ Fin.last (d + 1) := by
        intro heq
        rw [heq, kuhnBary_snoc_last] at hpos
        omega
      have hlt : (col (Fin.snoc c N)).val < d + 1 := by
        have : (col (Fin.snoc c N)).val ≠ d + 1 := fun h => hne (Fin.ext (by simp; omega))
        have := (col (Fin.snoc c N)).isLt; omega
      ext
      simp only [Fin.val_castSucc, colFace, hlt, ↓reduceDIte]
    have hcolFace : IsSpernerColoring d N colFace := by
      intro c hc
      rw [← kuhnBary_snoc_castSucc, hcolFace_eq c hc]
      exact hcol (Fin.snoc c N) (hsnoc_valid c hc)
    have hIH := ih colFace hcolFace
    -- Define the finite set of all doors `Doors`, split into `TopDoors` and `IntDoors`.
    let Doors : Finset (KuhnSimplex (d + 1) N × Fin (d + 2)) :=
      Finset.univ.filter fun p => IsDoor col p.1 p.2
    let TopDoors := Doors.filter fun p => IsTopBoundary p.1 p.2
    let IntDoors := Doors.filter fun p => ¬ IsTopBoundary p.1 p.2
    have hDoors_split : Doors.card = TopDoors.card + IntDoors.card :=
      (Finset.card_filter_add_card_filter_not (s := Doors)
        (p := fun p => IsTopBoundary p.1 p.2)).symm
    -- Step A: `Doors.card ≡ (Panchromatic).card (mod 2)` by grouping over `σ`.
    have hMod1 : Doors.card % 2 = (Finset.univ.filter (IsPanchromatic (N := N) col)).card % 2 := by
      have hcard_doors : Doors.card =
          ∑ σ : KuhnSimplex (d + 1) N,
            (Finset.univ.filter fun j : Fin (d + 2) => IsDoor col σ j).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.card_filter]
      have hcard_pan : (Finset.univ.filter (IsPanchromatic (N := N) col)).card =
          ∑ σ : KuhnSimplex (d + 1) N, if IsPanchromatic (N := N) col σ then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hcard_doors, hcard_pan]
      rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h := card_doors_mod_two (fun k => col (kuhnVertex (fun i => (σ.1.1 i).val) σ.1.2 k))
      have hrhs : (if IsPanchromatic (N := N) col σ then 1 else 0) % 2 =
          if IsPanchromatic (N := N) col σ then 1 else 0 := by split_ifs <;> rfl
      rw [hrhs]
      convert h <;> rfl
    -- Step B: `IntDoors.card` is even via the fixed-point-free involution `pivot`.
    let pivotFn : KuhnSimplex (d + 1) N × Fin (d + 2) → KuhnSimplex (d + 1) N × Fin (d + 2) :=
      fun p =>
        if hp : p ∈ IntDoors then
          let σ := p.1
          let j := p.2
          let v := fun i => (σ.1.1 i).val
          let π := σ.1.2
          let r := rawPivot v π j
          have hval : IsValidSimplex (d + 1) N r.1 r.2.1 := by
            have hdoor : IsDoor col σ j := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hnotTop : ¬ IsTopBoundary σ j := (Finset.mem_filter.mp hp).2
            dsimp only [r, rawPivot]
            split_ifs with h0 hl
            · have hj0 : j = 0 := Fin.ext (show j.val = 0 from h0)
              exact rawPivot_zero_valid σ (hj0 ▸ hnotTop)
            · have hjl : j = Fin.last (d + 1) := Fin.ext (show j.val = (Fin.last (d + 1)).val by simp [hl])
              exact rawPivot_last_valid σ (rawPivot_last_pos_of_door hcol σ (hjl ▸ hdoor))
            · exact rawPivot_interior_valid_of_door hcol σ j h0 hl hdoor
          (⟨(fun i => ⟨r.1 i, hval.1 i⟩, r.2.1), hval⟩, r.2.2)
        else p
    -- Check `pivotFn` is a fixed-point-free involution on `IntDoors`:
    have hpivot_verts : ∀ p (hp : p ∈ IntDoors),
        (Finset.univ.erase (pivotFn p).2).image
          (fun k => kuhnVertex (fun i => ((pivotFn p).1.1.1 i).val) (pivotFn p).1.1.2 k) =
        (Finset.univ.erase p.2).image
          (fun k => kuhnVertex (fun i => (p.1.1.1 i).val) p.1.1.2 k) := by
      intro ⟨σ, j⟩ hp
      have hdoor : IsDoor col σ j := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      simp only [pivotFn, hp, ↓reduceDIte]
      dsimp only [rawPivot]
      split_ifs with h0 hl
      · have hj0 : j = 0 := Fin.ext (show j.val = 0 from h0)
        subst hj0
        ext c
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hkl, rfl⟩
          have hklt : k.val < d + 1 := by
            have : k.val ≠ d + 1 := fun h => hkl (Fin.ext (show k.val = (Fin.last (d + 1)).val by simp [h]))
            have := k.isLt; omega
          refine ⟨(⟨k.val, hklt⟩ : Fin (d + 1)).succ, Fin.succ_ne_zero _, ?_⟩
          exact (rawPivot_zero_verts (fun i => (σ.1.1 i).val) σ.1.2 ⟨k.val, hklt⟩).symm
        · rintro ⟨k, hk0, rfl⟩
          have hkpos : 0 < k.val := Fin.pos_of_ne_zero hk0
          let m : Fin (d + 1) := ⟨k.val - 1, by omega⟩
          have hkm : k = m.succ := by ext; simp [m]; omega
          rw [hkm]
          refine ⟨m.castSucc, Fin.castSucc_ne_last m, ?_⟩
          exact rawPivot_zero_verts (fun i => (σ.1.1 i).val) σ.1.2 m
      · have hjl : j = Fin.last (d + 1) := Fin.ext (show j.val = (Fin.last (d + 1)).val by simp [hl])
        subst hjl
        have hpos := rawPivot_last_pos_of_door hcol σ hdoor
        ext c
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hk0, rfl⟩
          have hkpos : 0 < k.val := Fin.pos_of_ne_zero hk0
          let m : Fin (d + 1) := ⟨k.val - 1, by omega⟩
          have hkm : k = m.succ := by ext; simp [m]; omega
          rw [hkm]
          refine ⟨m.castSucc, Fin.castSucc_ne_last m, ?_⟩
          exact (rawPivot_last_verts (fun i => (σ.1.1 i).val) σ.1.2 hpos m).symm
        · rintro ⟨k, hkl, rfl⟩
          have hklt : k.val < d + 1 := by
            have : k.val ≠ d + 1 := fun h => hkl (Fin.ext (show k.val = (Fin.last (d + 1)).val by simp [h]))
            have := k.isLt; omega
          let m : Fin (d + 1) := ⟨k.val, hklt⟩
          have hkm : k = m.castSucc := Fin.ext rfl
          rw [hkm]
          refine ⟨m.succ, Fin.succ_ne_zero m, ?_⟩
          exact rawPivot_last_verts (fun i => (σ.1.1 i).val) σ.1.2 hpos m
      · ext c
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hkj, rfl⟩
          exact ⟨k, hkj, (rawPivot_interior_verts (fun i => (σ.1.1 i).val) σ.1.2 j h0 hl k hkj).symm⟩
        · rintro ⟨k, hkj, rfl⟩
          exact ⟨k, hkj, rawPivot_interior_verts (fun i => (σ.1.1 i).val) σ.1.2 j h0 hl k hkj⟩
    have hpivot_mem : ∀ p ∈ IntDoors, pivotFn p ∈ IntDoors := by
      intro p hp
      have hdoor : IsDoor col p.1 p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hdoor' : IsDoor col (pivotFn p).1 (pivotFn p).2 := by
        unfold IsDoor
        have h1 : (Finset.univ.erase (pivotFn p).2).image
            (fun k => col (kuhnVertex (fun i => ((pivotFn p).1.1.1 i).val) (pivotFn p).1.1.2 k)) =
            ((Finset.univ.erase (pivotFn p).2).image
              (fun k => kuhnVertex (fun i => ((pivotFn p).1.1.1 i).val) (pivotFn p).1.1.2 k)).image col := by
          rw [Finset.image_image]; rfl
        have h2 : (Finset.univ.erase p.2).image
            (fun k => col (kuhnVertex (fun i => (p.1.1.1 i).val) p.1.1.2 k)) =
            ((Finset.univ.erase p.2).image
              (fun k => kuhnVertex (fun i => (p.1.1.1 i).val) p.1.1.2 k)).image col := by
          rw [Finset.image_image]; rfl
        rw [h1, hpivot_verts p hp, ← h2]
        exact hdoor
      have hnotTop' : ¬ IsTopBoundary (pivotFn p).1 (pivotFn p).2 := by
        rcases p with ⟨σ, j⟩
        simp only [pivotFn, hp, ↓reduceDIte]
        dsimp only [rawPivot]
        split_ifs with h0 hl
        · intro h; have := congrArg Fin.val h.1; simp at this
        · intro h
          have hjl : j = Fin.last (d + 1) := Fin.ext (show j.val = (Fin.last (d + 1)).val by simp [hl])
          have hpos := rawPivot_last_pos_of_door hcol σ (hjl ▸ hdoor)
          have hπ : σ.1.2 (Fin.last d) = Fin.last d := by
            have := h.2.1
            simpa [Equiv.trans_apply, finCycleLeft_symm_zero] using this
          have hv : (subUnit (fun i => (σ.1.1 i).val) (σ.1.2 (Fin.last d)) (Fin.last d)) + 1 = N :=
            h.2.2
          rw [hπ] at hv hpos
          simp only [subUnit, ↓reduceIte] at hv
          have hlt := σ.2.1 (Fin.last d)
          omega
        · intro h
          exact h0 (congrArg Fin.val h.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdoor'⟩, hnotTop'⟩
    have hpivot_invol : ∀ p ∈ IntDoors, pivotFn (pivotFn p) = p := by
      intro ⟨σ, j⟩ hp
      have hp' : pivotFn (σ, j) ∈ IntDoors := hpivot_mem (σ, j) hp
      have hdoor : IsDoor col σ j := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have h1 : ∀ q ∈ IntDoors,
          (fun i => ((pivotFn q).1.1.1 i).val) =
            (rawPivot (fun i => (q.1.1.1 i).val) q.1.1.2 q.2).1 ∧
          (pivotFn q).1.1.2 = (rawPivot (fun i => (q.1.1.1 i).val) q.1.1.2 q.2).2.1 ∧
          (pivotFn q).2 = (rawPivot (fun i => (q.1.1.1 i).val) q.1.1.2 q.2).2.2 := by
        intro q hq
        simp [pivotFn, hq]
      obtain ⟨hv1, hπ1, hj1⟩ := h1 (σ, j) hp
      obtain ⟨hv2, hπ2, hj2⟩ := h1 (pivotFn (σ, j)) hp'
      have hraw : rawPivot (rawPivot (fun i => (σ.1.1 i).val) σ.1.2 j).1
            (rawPivot (fun i => (σ.1.1 i).val) σ.1.2 j).2.1
            (rawPivot (fun i => (σ.1.1 i).val) σ.1.2 j).2.2 =
          ((fun i => (σ.1.1 i).val), σ.1.2, j) := by
        by_cases h0 : j.val = 0
        · have hj0 : j = 0 := Fin.ext (show j.val = 0 from h0)
          subst hj0
          have hstep1 : rawPivot (fun i => (σ.1.1 i).val) σ.1.2 0 =
              (addUnit (fun i => (σ.1.1 i).val) (σ.1.2 0),
                (finCycleLeft d).trans σ.1.2, Fin.last (d + 1)) := by
            simp [rawPivot]
          rw [hstep1]
          have hstep2 : rawPivot (addUnit (fun i => (σ.1.1 i).val) (σ.1.2 0))
              ((finCycleLeft d).trans σ.1.2) (Fin.last (d + 1)) =
              (subUnit (addUnit (fun i => (σ.1.1 i).val) (σ.1.2 0))
                  (((finCycleLeft d).trans σ.1.2) (Fin.last d)),
                (finCycleLeft d).symm.trans ((finCycleLeft d).trans σ.1.2), 0) := by
            simp [rawPivot]
          rw [hstep2]
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · funext i
            simp only [Equiv.trans_apply, finCycleLeft_last, subUnit, addUnit]
            split_ifs <;> omega
          · ext x; simp
        · by_cases hl : j.val = d + 1
          · have hjl : j = Fin.last (d + 1) :=
              Fin.ext (show j.val = (Fin.last (d + 1)).val by simp [hl])
            have hpos := rawPivot_last_pos_of_door hcol σ (hjl ▸ hdoor)
            subst hjl
            have hstep1 : rawPivot (fun i => (σ.1.1 i).val) σ.1.2 (Fin.last (d + 1)) =
                (subUnit (fun i => (σ.1.1 i).val) (σ.1.2 (Fin.last d)),
                  (finCycleLeft d).symm.trans σ.1.2, 0) := by
              simp [rawPivot]
            rw [hstep1]
            have hstep2 : rawPivot (subUnit (fun i => (σ.1.1 i).val) (σ.1.2 (Fin.last d)))
                ((finCycleLeft d).symm.trans σ.1.2) 0 =
                (addUnit (subUnit (fun i => (σ.1.1 i).val) (σ.1.2 (Fin.last d)))
                    (((finCycleLeft d).symm.trans σ.1.2) 0),
                  (finCycleLeft d).trans ((finCycleLeft d).symm.trans σ.1.2), Fin.last (d + 1)) := by
              simp [rawPivot]
            rw [hstep2]
            refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · funext i
              simp only [Equiv.trans_apply, finCycleLeft_symm_zero, addUnit, subUnit]
              split_ifs with hi
              · subst hi; omega
              · rfl
            · ext x; simp
          · have hstep1 : rawPivot (fun i => (σ.1.1 i).val) σ.1.2 j =
                ((fun i => (σ.1.1 i).val),
                  (Equiv.swap (⟨j.val - 1, by omega⟩ : Fin (d + 1)) ⟨j.val, by omega⟩).trans σ.1.2,
                  j) := by
              simp [rawPivot, h0, hl]
            rw [hstep1]
            simp only [rawPivot, h0, hl, ↓reduceDIte]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            ext x; simp
      apply Prod.ext
      · apply Subtype.ext; apply Prod.ext
        · funext i; apply Fin.ext
          rw [congrFun hv2 i, hv1, hπ1, hj1]
          exact congrFun (congrArg Prod.fst hraw) i
        · rw [hπ2, hv1, hπ1, hj1]
          exact congrArg (fun x => x.2.1) hraw
      · rw [hj2, hv1, hπ1, hj1]
        exact congrArg (fun x => x.2.2) hraw
    have hpivot_ne : ∀ p ∈ IntDoors, pivotFn p ≠ p := by
      intro ⟨σ, j⟩ hp heq
      simp only [pivotFn, hp, ↓reduceDIte] at heq
      dsimp only [rawPivot] at heq
      split_ifs at heq with h0 hl
      · have h2 := congrArg (fun x => x.2.val) heq
        dsimp only [Fin.val_last] at h2
        omega
      · have h2 := congrArg (fun x => x.2.val) heq
        dsimp only [Fin.val_zero] at h2
        omega
      · have h1 := congrArg (fun x => x.1.1.2 ⟨j.val - 1, by omega⟩) heq
        dsimp only [Equiv.trans_apply] at h1
        rw [Equiv.swap_apply_left] at h1
        have hfin : (⟨j.val, by omega⟩ : Fin (d + 1)) = ⟨j.val - 1, by omega⟩ :=
          σ.1.2.injective h1
        have := congrArg Fin.val hfin
        dsimp only at this
        omega
    have hInt_even : Even IntDoors.card :=
      even_card_of_invol IntDoors pivotFn hpivot_mem hpivot_invol hpivot_ne
    -- Step C: Bijection between `TopDoors` and panchromatic `d`-simplices for `colFace`.
    have hTop_card : TopDoors.card =
        (Finset.univ.filter (IsPanchromatic (N := N) colFace)).card := by
      refine Finset.card_bij
        (fun p hp =>
          let σ := p.1
          let htop : IsTopBoundary σ p.2 := (Finset.mem_filter.mp hp).2
          have hval : IsValidSimplex d N (fun i : Fin d => (σ.1.1 i.castSucc).val)
              (restrictPermLast σ.1.2 htop.2.1) := by
            refine ⟨fun i => σ.2.1 i.castSucc,
              fun i₁ i₂ hij => σ.2.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
              fun i₁ i₂ hlt heq => ?_⟩
            have hord := σ.2.2.2 i₁.castSucc i₂.castSucc
              (Fin.castSucc_lt_castSucc_iff.mpr hlt) heq
            have hpos1 : 0 < (σ.1.2.symm i₁.castSucc).val := by
              by_contra h0
              have hz : σ.1.2.symm i₁.castSucc = 0 :=
                Fin.ext (show (σ.1.2.symm i₁.castSucc).val = 0 by omega)
              have := (Equiv.symm_apply_eq σ.1.2).mp hz
              rw [htop.2.1] at this
              have : i₁.val = d := congrArg Fin.val this
              omega
            have hpos2 : 0 < (σ.1.2.symm i₂.castSucc).val := by
              by_contra h0
              have hz : σ.1.2.symm i₂.castSucc = 0 :=
                Fin.ext (show (σ.1.2.symm i₂.castSucc).val = 0 by omega)
              have := (Equiv.symm_apply_eq σ.1.2).mp hz
              rw [htop.2.1] at this
              have : i₂.val = d := congrArg Fin.val this
              omega
            change (σ.1.2.symm i₂.castSucc).val - 1 < (σ.1.2.symm i₁.castSucc).val - 1
            have : (σ.1.2.symm i₂.castSucc).val < (σ.1.2.symm i₁.castSucc).val := hord
            omega
          (⟨(fun i => σ.1.1 i.castSucc, restrictPermLast σ.1.2 htop.2.1), hval⟩ : KuhnSimplex d N))
        ?_ ?_ ?_
      · intro ⟨σ, j⟩ hp
        have hdoor : IsDoor col σ j := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have htop : IsTopBoundary σ j := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hvert : ∀ k : Fin (d + 1),
            kuhnVertex (fun i => (σ.1.1 i).val) σ.1.2 k.succ =
              Fin.snoc (kuhnVertex (fun i : Fin d => (σ.1.1 i.castSucc).val)
                (restrictPermLast σ.1.2 htop.2.1) k) N := by
          intro k
          funext i
          by_cases hi : i.val < d
          · let i' : Fin d := ⟨i.val, hi⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            simp only [Fin.snoc_castSucc, kuhnVertex, Fin.val_succ]
            have hpos : 0 < (σ.1.2.symm i'.castSucc).val := by
              by_contra h0
              have hz : σ.1.2.symm i'.castSucc = 0 :=
                Fin.ext (show (σ.1.2.symm i'.castSucc).val = 0 by omega)
              have := (Equiv.symm_apply_eq σ.1.2).mp hz
              rw [htop.2.1] at this
              have : i'.val = d := congrArg Fin.val this
              omega
            have hiff : (σ.1.2.symm i'.castSucc).val < k.val + 1 ↔
                ((restrictPermLast σ.1.2 htop.2.1).symm i').val < k.val := by
              change (σ.1.2.symm i'.castSucc).val < k.val + 1 ↔
                (σ.1.2.symm i'.castSucc).val - 1 < k.val
              omega
            simp [hiff]
          · have hlast : i = Fin.last d := Fin.ext (by simp; have := i.isLt; omega)
            subst hlast
            simp only [Fin.snoc_last, kuhnVertex, Fin.val_succ]
            have hsymm : σ.1.2.symm (Fin.last d) = 0 := by
              rw [← htop.2.1, Equiv.symm_apply_apply]
            rw [hsymm]
            simp [htop.2.2]
        have hsurj : Function.Surjective (fun k : Fin (d + 1) =>
            colFace (kuhnVertex (fun i : Fin d => (σ.1.1 i.castSucc).val)
              (restrictPermLast σ.1.2 htop.2.1) k)) := by
          intro c
          have hc_mem : c.castSucc ∈ Finset.univ.erase (Fin.last (d + 1)) :=
            Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last c, Finset.mem_univ _⟩
          rw [← hdoor, htop.1] at hc_mem
          obtain ⟨k, hk_mem, hcolk⟩ := Finset.mem_image.mp hc_mem
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk_mem).1
          have hkpos : 0 < k.val := Fin.pos_of_ne_zero hk0
          let m : Fin (d + 1) := ⟨k.val - 1, by omega⟩
          have hkm : k = m.succ := by ext; simp [m]; omega
          refine ⟨m, ?_⟩
          apply Fin.castSucc_injective
          have hm_valid : IsValidVertex d N
              (kuhnVertex (fun i : Fin d => (σ.1.1 i.castSucc).val)
                (restrictPermLast σ.1.2 htop.2.1) m) := by
            apply isValidVertex_kuhnVertex
            refine ⟨fun i => σ.2.1 i.castSucc,
              fun i₁ i₂ hij => σ.2.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
              fun i₁ i₂ hlt heq => ?_⟩
            have hord := σ.2.2.2 i₁.castSucc i₂.castSucc
              (Fin.castSucc_lt_castSucc_iff.mpr hlt) heq
            have hpos1 : 0 < (σ.1.2.symm i₁.castSucc).val := by
              by_contra h0
              have hz : σ.1.2.symm i₁.castSucc = 0 :=
                Fin.ext (show (σ.1.2.symm i₁.castSucc).val = 0 by omega)
              have := (Equiv.symm_apply_eq σ.1.2).mp hz
              rw [htop.2.1] at this
              have : i₁.val = d := congrArg Fin.val this
              omega
            have hpos2 : 0 < (σ.1.2.symm i₂.castSucc).val := by
              by_contra h0
              have hz : σ.1.2.symm i₂.castSucc = 0 :=
                Fin.ext (show (σ.1.2.symm i₂.castSucc).val = 0 by omega)
              have := (Equiv.symm_apply_eq σ.1.2).mp hz
              rw [htop.2.1] at this
              have : i₂.val = d := congrArg Fin.val this
              omega
            change (σ.1.2.symm i₂.castSucc).val - 1 < (σ.1.2.symm i₁.castSucc).val - 1
            have : (σ.1.2.symm i₂.castSucc).val < (σ.1.2.symm i₁.castSucc).val := hord
            omega
          rw [hcolFace_eq _ hm_valid, ← hvert m, ← hkm, hcolk]
        exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      · intro ⟨σ₁, j₁⟩ hp₁ ⟨σ₂, j₂⟩ hp₂ heq
        have ht₁ : IsTopBoundary σ₁ j₁ := (Finset.mem_filter.mp hp₁).2
        have ht₂ : IsTopBoundary σ₂ j₂ := (Finset.mem_filter.mp hp₂).2
        have hv_eq : ∀ i : Fin d, σ₁.1.1 i.castSucc = σ₂.1.1 i.castSucc := fun i =>
          congrFun (congrArg (fun x : KuhnSimplex d N => x.1.1) heq) i
        have hπ_eq : restrictPermLast σ₁.1.2 ht₁.2.1 = restrictPermLast σ₂.1.2 ht₂.2.1 :=
          congrArg (fun x : KuhnSimplex d N => x.1.2) heq
        apply Prod.ext
        · apply Subtype.ext; apply Prod.ext
          · funext i
            by_cases hi : i.val < d
            · exact hv_eq ⟨i.val, hi⟩
            · have hlast : i = Fin.last d := Fin.ext (by simp; have := i.isLt; omega)
              subst hlast; apply Fin.ext
              exact Nat.add_right_cancel (ht₁.2.2.trans ht₂.2.2.symm)
          · ext k
            by_cases hk : k.val = 0
            · have hk0 : k = 0 := Fin.ext (show k.val = 0 from hk)
              rw [hk0, ht₁.2.1, ht₂.2.1]
            · let m : Fin d := ⟨k.val - 1, by omega⟩
              have hkm : k = m.succ := by ext; simp [m]; omega
              rw [hkm]
              have := congrArg (fun e : Equiv.Perm (Fin d) => (e m).val) hπ_eq
              simpa [restrictPermLast] using this
        · rw [ht₁.1, ht₂.1]
      · intro τ hτ
        have hpan : IsPanchromatic (N := N) colFace τ := (Finset.mem_filter.mp hτ).2
        let v' : Fin (d + 1) → Fin N := Fin.snoc τ.1.1 ⟨N - 1, by omega⟩
        let π' : Equiv.Perm (Fin (d + 1)) := extendPermLast τ.1.2
        have hval : IsValidSimplex (d + 1) N (fun i => (v' i).val) π' := by
          refine ⟨fun i => (v' i).isLt, ?_, ?_⟩
          · intro i j hij
            by_cases hj : j.val < d
            · have hi : i.val < d := lt_of_le_of_lt hij hj
              simp only [v', Fin.snoc, hi, hj, ↓reduceDIte, cast_eq]
              exact τ.2.2.1 (show (⟨i.val, hi⟩ : Fin d) ≤ ⟨j.val, hj⟩ from hij)
            · have hlast : j = Fin.last d := Fin.ext (by simp; have := j.isLt; omega)
              subst hlast
              by_cases hi : i.val < d
              · simp only [v', Fin.snoc, hi, ↓reduceDIte, cast_eq, Fin.val_last, lt_self_iff_false]
                have := τ.2.1 ⟨i.val, hi⟩; omega
              · have hlast' : i = Fin.last d := Fin.ext (by simp; have := i.isLt; omega)
                subst hlast'; exact le_rfl
          · intro i j hlt heq
            by_cases hj : j.val < d
            · have hi : i.val < d := lt_trans hlt hj
              have heq' : (τ.1.1 ⟨i.val, hi⟩).val = (τ.1.1 ⟨j.val, hj⟩).val := by
                have h1 : v' i = τ.1.1 ⟨i.val, hi⟩ := by
                  simpa [v'] using Fin.snoc_castSucc (α := fun _ => Fin N) ⟨N - 1, by omega⟩ τ.1.1 ⟨i.val, hi⟩
                have h2 : v' j = τ.1.1 ⟨j.val, hj⟩ := by
                  simpa [v'] using Fin.snoc_castSucc (α := fun _ => Fin N) ⟨N - 1, by omega⟩ τ.1.1 ⟨j.val, hj⟩
                simpa [h1, h2] using heq
              have hord := τ.2.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hlt heq'
              have hne1 : i.val ≠ d := by omega
              have hne2 : j.val ≠ d := by omega
              change (π'.symm j).val < (π'.symm i).val
              simp only [π', extendPermLast, Equiv.coe_fn_symm_mk, hne1, hne2, ↓reduceDIte,
                Fin.val_succ]
              have : (τ.1.2.symm ⟨j.val, hj⟩).val < (τ.1.2.symm ⟨i.val, hi⟩).val := hord
              omega
            · have hlast : j = Fin.last d := Fin.ext (by simp; have := j.isLt; omega)
              subst hlast
              have hne1 : i.val ≠ d := by
                have : i.val < (Fin.last d).val := hlt; simp at this; omega
              change (π'.symm (Fin.last d)).val < (π'.symm i).val
              simp [π', extendPermLast, hne1]
        let σ' : KuhnSimplex (d + 1) N := ⟨(v', π'), hval⟩
        have htop' : IsTopBoundary σ' 0 := by
          refine ⟨rfl, ?_, ?_⟩
          · simp [σ', π', extendPermLast]
          · simp [σ', v']; omega
        have hvert' : ∀ k : Fin (d + 1),
            kuhnVertex (fun i => (σ'.1.1 i).val) σ'.1.2 k.succ =
              Fin.snoc (kuhnVertex (fun i => (τ.1.1 i).val) τ.1.2 k) N := by
          intro k; funext i
          by_cases hi : i.val < d
          · let i' : Fin d := ⟨i.val, hi⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            have hne : i'.castSucc.val ≠ d := by simp; omega
            simp only [σ', v', π', Fin.snoc_castSucc, kuhnVertex,
              extendPermLast, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte, Fin.val_succ]
            have hiff : (τ.1.2.symm i').val + 1 < k.val + 1 ↔
                (τ.1.2.symm i').val < k.val := by omega
            simp [hiff]
          · have hlast : i = Fin.last d := Fin.ext (by simp; have := i.isLt; omega)
            subst hlast
            simp only [σ', v', π', Fin.snoc_last, kuhnVertex, extendPermLast,
              Equiv.coe_fn_symm_mk, Fin.val_last, ↓reduceDIte, Fin.val_succ, Fin.val_zero]
            have : 0 < k.val + 1 := by omega
            simp [this]; omega
        have hdoor' : IsDoor col σ' 0 := by
          unfold IsDoor
          ext c
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨k, hk0, rfl⟩
            have hkpos : 0 < k.val := Fin.pos_of_ne_zero hk0
            let m : Fin (d + 1) := ⟨k.val - 1, by omega⟩
            have hkm : k = m.succ := by ext; simp [m]; omega
            rw [hkm, hvert' m, ← hcolFace_eq _ (isValidVertex_kuhnVertex τ.2 m)]
            exact Fin.castSucc_ne_last _
          · intro hc
            have hlt : c.val < d + 1 := by
              have : c.val ≠ d + 1 := fun h => hc (Fin.ext (by simp; omega))
              have := c.isLt; omega
            obtain ⟨m, hm⟩ := hpan.2 ⟨c.val, hlt⟩
            dsimp only at hm
            refine ⟨m.succ, Fin.succ_ne_zero m, ?_⟩
            rw [hvert' m, ← hcolFace_eq _ (isValidVertex_kuhnVertex τ.2 m), hm]
            exact Fin.ext rfl
        refine ⟨(σ', 0), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdoor'⟩, htop'⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · funext i; simp [σ', v']
        · ext k; simp [σ', π', restrictPermLast, extendPermLast]
    -- Combine Steps A, B, C and IH!
    rw [Nat.odd_iff] at hIH ⊢
    rcases hInt_even with ⟨t, ht⟩
    omega

/-- **Sperner's Lemma**: Every Sperner coloring of the Kuhn triangulation of `Δ^d` at mesh `N ≥ 1`
has at least one panchromatic `d`-simplex. -/
theorem sperner_lemma (d N : ℕ) (hN : 1 ≤ N)
    (col : (Fin d → ℕ) → Fin (d + 1)) (hcol : IsSpernerColoring d N col) :
    ∃ σ : KuhnSimplex d N, IsPanchromatic (N := N) col σ := by
  have hodd := sperner_lemma_odd d N hN col hcol
  have hpos : 0 < (Finset.univ.filter (IsPanchromatic (N := N) col)).card := by
    rcases hodd with ⟨k, hk⟩; omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

/-! ### Brouwer's Fixed-Point Theorem on `stdSimplex d` and `prodSimplex K d` -/

/-- Map a discrete cumulative vertex `c` at mesh `N ≥ 1` into `stdSimplex d`. -/
private noncomputable def toSimplex (d N : ℕ) (c : Fin d → ℕ) : Fin (d + 1) → ℝ :=
  fun i => (kuhnBary d N c i : ℝ) / (N : ℝ)

private lemma toSimplex_mem {d N : ℕ} (hN : 1 ≤ N) {c : Fin d → ℕ} (hc : IsValidVertex d N c) :
    toSimplex d N c ∈ stdSimplex d := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
  unfold toSimplex
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_kuhnBary hc, div_self hNpos.ne']

private lemma dist_toSimplex_kuhnVertex_le {d N : ℕ} (hN : 1 ≤ N)
    {v : Fin d → ℕ} {π : Equiv.Perm (Fin d)} (hσ : IsValidSimplex d N v π)
    (k l : Fin (d + 1)) :
    dist (toSimplex d N (kuhnVertex v π k)) (toSimplex d N (kuhnVertex v π l)) ≤ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [dist_pi_le_iff (div_nonneg (by norm_num) hNpos.le)]
  intro i
  rw [Real.dist_eq]
  unfold toSimplex
  rw [← sub_div, abs_div, abs_of_pos hNpos]
  apply div_le_div_of_nonneg_right _ hNpos.le
  have hpad : ∀ m : Fin (d + 2),
      |(padCoord d N (kuhnVertex v π k) m : ℝ) - (padCoord d N (kuhnVertex v π l) m : ℝ)| ≤ 1 := by
    intro m
    unfold padCoord
    split_ifs with h0 hd
    · simp
    · unfold kuhnVertex
      push_cast
      split_ifs <;> norm_num
    · simp
  have hmk := padCoord_monotone (isValidVertex_kuhnVertex hσ k)
  have hml := padCoord_monotone (isValidVertex_kuhnVertex hσ l)
  have hle_k : padCoord d N (kuhnVertex v π k) i.castSucc ≤
      padCoord d N (kuhnVertex v π k) i.succ := hmk (Fin.castSucc_le_succ i)
  have hle_l : padCoord d N (kuhnVertex v π l) i.castSucc ≤
      padCoord d N (kuhnVertex v π l) i.succ := hml (Fin.castSucc_le_succ i)
  unfold kuhnBary
  rw [Nat.cast_sub hle_k, Nat.cast_sub hle_l]
  have htri : |((padCoord d N (kuhnVertex v π k) i.succ : ℝ) -
        (padCoord d N (kuhnVertex v π k) i.castSucc : ℝ)) -
      ((padCoord d N (kuhnVertex v π l) i.succ : ℝ) -
        (padCoord d N (kuhnVertex v π l) i.castSucc : ℝ))| =
      |((padCoord d N (kuhnVertex v π k) i.succ : ℝ) -
        (padCoord d N (kuhnVertex v π l) i.succ : ℝ)) -
      ((padCoord d N (kuhnVertex v π k) i.castSucc : ℝ) -
        (padCoord d N (kuhnVertex v π l) i.castSucc : ℝ))| := by ring_nf
  rw [htri]
  calc |((padCoord d N (kuhnVertex v π k) i.succ : ℝ) -
          (padCoord d N (kuhnVertex v π l) i.succ : ℝ)) -
        ((padCoord d N (kuhnVertex v π k) i.castSucc : ℝ) -
          (padCoord d N (kuhnVertex v π l) i.castSucc : ℝ))|
      ≤ |(padCoord d N (kuhnVertex v π k) i.succ : ℝ) -
          (padCoord d N (kuhnVertex v π l) i.succ : ℝ)| +
        |(padCoord d N (kuhnVertex v π k) i.castSucc : ℝ) -
          (padCoord d N (kuhnVertex v π l) i.castSucc : ℝ)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (hpad i.succ) (hpad i.castSucc)
    _ = 2 := by norm_num

/-- **Brouwer's Fixed-Point Theorem on the Standard Simplex `Δ^d`**:
Every continuous map from `stdSimplex d` into itself has a fixed point. -/
theorem brouwer_stdSimplex (d : ℕ) (T : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hT_cont : ContinuousOn T (stdSimplex d))
    (hT_maps : MapsTo T (stdSimplex d) (stdSimplex d)) :
    ∃ x ∈ stdSimplex d, T x = x := by
  -- For each `x ∈ stdSimplex d`, pick an index `i` with `x i > 0` and `T x i ≤ x i`.
  have hex : ∀ x ∈ stdSimplex d, ∃ i : Fin (d + 1), 0 < x i ∧ T x i ≤ x i := by
    intro x hx
    by_contra hnot
    push Not at hnot
    have hTx := hT_maps hx
    have hpos_ex : ∃ i₀ : Fin (d + 1), 0 < x i₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∀ i, x i = 0 := fun i => le_antisymm (hall i) (hx.1 i)
      have hsum := hx.2
      simp [h0] at hsum
    obtain ⟨i₀, hi₀⟩ := hpos_ex
    have hlt : ∑ i : Fin (d + 1), x i < ∑ i : Fin (d + 1), T x i := by
      apply Finset.sum_lt_sum
      · intro i _
        rcases eq_or_lt_of_le (hx.1 i) with heq | hpos
        · rw [← heq]; exact hTx.1 i
        · exact (hnot i hpos).le
      · exact ⟨i₀, Finset.mem_univ _, hnot i₀ hi₀⟩
    linarith [hx.2, hTx.2]
  -- For each mesh size `N = n + 1`, apply Sperner's lemma to obtain a panchromatic simplex.
  have hpan : ∀ n : ℕ, ∃ σ : KuhnSimplex d (n + 1),
      ∀ i : Fin (d + 1), ∃ k : Fin (d + 1),
        let y := toSimplex d (n + 1) (kuhnVertex (fun r => (σ.1.1 r).val) σ.1.2 k)
        T y i ≤ y i := by
    intro n
    let N := n + 1
    let col : (Fin d → ℕ) → Fin (d + 1) := fun c =>
      if hc : IsValidVertex d N c then
        Classical.choose (hex (toSimplex d N c) (toSimplex_mem (by omega) hc))
      else 0
    have hcol : IsSpernerColoring d N col := by
      intro c hc
      have hspec := Classical.choose_spec (hex (toSimplex d N c) (toSimplex_mem (by omega) hc))
      have hpos : 0 < toSimplex d N c (col c) := by
        simpa [col, hc] using hspec.1
      unfold toSimplex at hpos
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [div_pos_iff_of_pos_right hNpos] at hpos
      exact_mod_cast hpos
    obtain ⟨σ, hσ⟩ := sperner_lemma d N (by omega) col hcol
    refine ⟨σ, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hσ.2 i
    dsimp only at hk
    refine ⟨k, ?_⟩
    have hvk := isValidVertex_kuhnVertex σ.2 k
    have hspec := Classical.choose_spec (hex (toSimplex d N (kuhnVertex (fun r => (σ.1.1 r).val) σ.1.2 k))
      (toSimplex_mem (by omega) hvk))
    have hcoleq : col (kuhnVertex (fun r => (σ.1.1 r).val) σ.1.2 k) =
        Classical.choose (hex (toSimplex d N (kuhnVertex (fun r => (σ.1.1 r).val) σ.1.2 k))
          (toSimplex_mem (by omega) hvk)) := by
      simp [col, hvk]
    rw [← hcoleq, hk] at hspec
    exact hspec.2
  choose σ hσ using hpan
  let xSeq : ℕ → Fin (d + 1) → ℝ := fun n =>
    toSimplex d (n + 1) (kuhnVertex (fun r => ((σ n).1.1 r).val) (σ n).1.2 0)
  have hxSeq_mem : ∀ n, xSeq n ∈ stdSimplex d := fun n =>
    toSimplex_mem (by omega) (isValidVertex_kuhnVertex (σ n).2 0)
  obtain ⟨x, hx_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_stdSimplex d).tendsto_subseq hxSeq_mem
  -- For every coordinate `i`, show `T x i ≤ x i`.
  have hle : ∀ i : Fin (d + 1), T x i ≤ x i := by
    intro i
    choose k hk using fun n => hσ n i
    let ySeq : ℕ → Fin (d + 1) → ℝ := fun n =>
      toSimplex d (n + 1) (kuhnVertex (fun r => ((σ n).1.1 r).val) (σ n).1.2 (k n))
    have hySeq_mem : ∀ n, ySeq n ∈ stdSimplex d := fun n =>
      toSimplex_mem (by omega) (isValidVertex_kuhnVertex (σ n).2 (k n))
    have hdist_zero : Tendsto (fun r => dist (ySeq (φ r)) (xSeq (φ r))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg)
        (fun r => dist_toSimplex_kuhnVertex_le (by omega) (σ (φ r)).2 (k (φ r)) 0) ?_
      have hdiv : Tendsto (fun r : ℕ => (2 : ℝ) / ((φ r + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun r : ℕ => ((φ r + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        simpa using tendsto_const_nhds.div_atTop hnat
      exact hdiv
    have hy_lim : Tendsto (fun r => ySeq (φ r)) atTop (𝓝 x) :=
      hφ_lim.congr_dist (by simpa [dist_comm] using hdist_zero)
    have hTy_lim : Tendsto (fun r => T (ySeq (φ r)) i) atTop (𝓝 (T x i)) := by
      have hcont_at : ContinuousWithinAt T (stdSimplex d) x := hT_cont x hx_mem
      have hT_lim : Tendsto (fun r => T (ySeq (φ r))) atTop (𝓝 (T x)) :=
        hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
          (Eventually.of_forall fun r => hySeq_mem (φ r)))
      exact (continuous_apply i).continuousAt.tendsto.comp hT_lim
    have hyi_lim : Tendsto (fun r => ySeq (φ r) i) atTop (𝓝 (x i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hy_lim
    exact le_of_tendsto_of_tendsto' hTy_lim hyi_lim (fun r => hk (φ r))
  -- Since `∑ T x i = 1 = ∑ x i` and `T x i ≤ x i` for all `i`, `T x = x`.
  refine ⟨x, hx_mem, ?_⟩
  funext i
  by_contra hne
  have hlt : T x i < x i := lt_of_le_of_ne (hle i) hne
  have hsum_lt : ∑ j : Fin (d + 1), T x j < ∑ j : Fin (d + 1), x j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
  linarith [hx_mem.2, (hT_maps hx_mem).2]

/-- **Product-Simplex Brouwer Fixed-Point Theorem**:
Every continuous map from `prodSimplex K d` (`K` copies of `Δ^d`) into itself has a fixed point. -/
theorem brouwer_prod_stdSimplex (K d : ℕ)
    (T : (Fin K → Fin (d + 1) → ℝ) → (Fin K → Fin (d + 1) → ℝ))
    (hT_cont : ContinuousOn T (prodSimplex K d))
    (hT_maps : MapsTo T (prodSimplex K d) (prodSimplex K d)) :
    ∃ p ∈ prodSimplex K d, T p = p := by
  by_cases hK : K = 0
  · subst hK
    refine ⟨Fin.elim0, fun k => k.elim0, ?_⟩
    funext k; exact k.elim0
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  let D := K * (d + 1) - 1
  have hD : D + 1 = K * (d + 1) := by
    have : 1 ≤ K * (d + 1) := Nat.mul_pos hKpos (Nat.succ_pos d)
    omega
  let e : Fin K × Fin (d + 1) ≃ Fin (D + 1) :=
    finProdFinEquiv.trans (finCongr hD.symm)
  -- For each `n : ℕ`, let `ε = 1 / (n + 1) > 0` and apply `brouwer_stdSimplex` on `Δ^D`.
  have happrox : ∀ n : ℕ, ∃ p ∈ prodSimplex K d,
      ∀ k i, |p k i - T p k i| ≤ (K : ℝ) * ((d : ℝ) + 1) / ((n : ℝ) + 1) := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let proj : (Fin (D + 1) → ℝ) → (Fin K → Fin (d + 1) → ℝ) := fun z k i =>
      (z (e (k, i)) + ε) / ∑ j : Fin (d + 1), (z (e (k, j)) + ε)
    let pack : (Fin K → Fin (d + 1) → ℝ) → (Fin (D + 1) → ℝ) := fun q idx =>
      q (e.symm idx).1 (e.symm idx).2 / (K : ℝ)
    have hden_pos : ∀ z ∈ stdSimplex D, ∀ k : Fin K,
        0 < ∑ j : Fin (d + 1), (z (e (k, j)) + ε) := by
      intro z hz k
      apply Finset.sum_pos
      · intro j _; linarith [hz.1 (e (k, j))]
      · exact Finset.univ_nonempty
    have hproj_maps : MapsTo proj (stdSimplex D) (prodSimplex K d) := by
      intro z hz k
      have hdpos := hden_pos z hz k
      refine ⟨fun i => div_nonneg (by linarith [hz.1 (e (k, i))]) hdpos.le, ?_⟩
      unfold proj
      rw [← Finset.sum_div, div_self hdpos.ne']
    have hproj_cont : ContinuousOn proj (stdSimplex D) := by
      refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun i => ?_
      refine ContinuousOn.div ?_ ?_ (fun z hz => (hden_pos z hz k).ne')
      · exact (continuous_apply (e (k, i))).continuousOn.add continuousOn_const
      · exact continuousOn_sum_finset Finset.univ
          (fun j (z : Fin (D + 1) → ℝ) => z (e (k, j)) + ε)
          (fun j _ => (continuous_apply (e (k, j))).continuousOn.add continuousOn_const)
    have hpack_maps : MapsTo pack (prodSimplex K d) (stdSimplex D) := by
      intro q hq
      refine ⟨fun idx => div_nonneg ((hq (e.symm idx).1).1 (e.symm idx).2) hKR.le, ?_⟩
      unfold pack
      rw [← Finset.sum_div]
      have hsum : ∑ idx : Fin (D + 1), q (e.symm idx).1 (e.symm idx).2 = (K : ℝ) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        have : ∀ k : Fin K, ∑ i : Fin (d + 1), q k i = 1 := fun k => (hq k).2
        simp [this]
      rw [hsum, div_self hKR.ne']
    have hpack_cont : Continuous pack :=
      continuous_pi fun idx =>
        ((continuous_apply (e.symm idx).2).comp (continuous_apply (e.symm idx).1)).div_const _
    have hcomp_cont : ContinuousOn (fun z => pack (T (proj z))) (stdSimplex D) :=
      hpack_cont.comp_continuousOn (hT_cont.comp hproj_cont hproj_maps)
    have hcomp_maps : MapsTo (fun z => pack (T (proj z))) (stdSimplex D) (stdSimplex D) :=
      fun z hz => hpack_maps (hT_maps (hproj_maps hz))
    obtain ⟨z, hz_mem, hz_fix⟩ := brouwer_stdSimplex D _ hcomp_cont hcomp_maps
    let p := proj z
    have hp_mem : p ∈ prodSimplex K d := hproj_maps hz_mem
    refine ⟨p, hp_mem, fun k i => ?_⟩
    have hz_eq : ∀ k' j', z (e (k', j')) = T p k' j' / (K : ℝ) := by
      intro k' j'
      have := congrFun hz_fix (e (k', j'))
      simpa [pack, p] using this.symm
    have hsum_den : ∑ j : Fin (d + 1), (z (e (k, j)) + ε) =
        1 / (K : ℝ) + ((d : ℝ) + 1) * ε := by
      simp_rw [hz_eq, Finset.sum_add_distrib, ← Finset.sum_div, (hT_maps hp_mem k).2]
      simp [Nat.cast_add]
    have hp_eq : p k i = (T p k i / (K : ℝ) + ε) / (1 / (K : ℝ) + ((d : ℝ) + 1) * ε) := by
      change (z (e (k, i)) + ε) / ∑ j : Fin (d + 1), (z (e (k, j)) + ε) = _
      rw [hz_eq, hsum_den]
    have hden_pos' : 0 < 1 / (K : ℝ) + ((d : ℝ) + 1) * ε := by positivity
    have hdiff : p k i - T p k i = (K : ℝ) * ε * (1 - ((d : ℝ) + 1) * p k i) := by
      have hmul : p k i * (1 / (K : ℝ) + ((d : ℝ) + 1) * ε) = T p k i / (K : ℝ) + ε := by
        rw [hp_eq, div_mul_cancel₀ _ hden_pos'.ne']
      have hK_ne : (K : ℝ) ≠ 0 := hKR.ne'
      field_simp at hmul ⊢
      linarith
    have hp_le1 : p k i ≤ 1 := by
      have hle : p k i ≤ ∑ j : Fin (d + 1), p k j :=
        Finset.single_le_sum (fun j _ => (hp_mem k).1 j) (Finset.mem_univ i)
      linarith [(hp_mem k).2]
    have hp_nn : 0 ≤ p k i := (hp_mem k).1 i
    have hbd : |1 - ((d : ℝ) + 1) * p k i| ≤ (d : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [hdiff, abs_mul, abs_of_pos (mul_pos hKR hε)]
    calc (K : ℝ) * ε * |1 - ((d : ℝ) + 1) * p k i|
        ≤ (K : ℝ) * ε * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hbd (mul_pos hKR hε).le
      _ = (K : ℝ) * ((d : ℝ) + 1) / ((n : ℝ) + 1) := by
          dsimp only [ε]; ring
  choose pSeq hpSeq_mem hpSeq_bound using happrox
  obtain ⟨p, hp_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_prodSimplex K d).tendsto_subseq hpSeq_mem
  have hT_lim : Tendsto (fun r => T (pSeq (φ r))) atTop (𝓝 (T p)) :=
    (hT_cont p hp_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun r => hpSeq_mem (φ r)))
  refine ⟨p, hp_mem, ?_⟩
  funext k i
  have hpi : Tendsto (fun r => pSeq (φ r) k i) atTop (𝓝 (p k i)) :=
    (continuous_apply i).continuousAt.tendsto.comp
      ((continuous_apply k).continuousAt.tendsto.comp hφ_lim)
  have hTpi : Tendsto (fun r => T (pSeq (φ r)) k i) atTop (𝓝 (T p k i)) :=
    (continuous_apply i).continuousAt.tendsto.comp
      ((continuous_apply k).continuousAt.tendsto.comp hT_lim)
  have hdiff_lim : Tendsto (fun r => |pSeq (φ r) k i - T (pSeq (φ r)) k i|) atTop
      (𝓝 |p k i - T p k i|) :=
    (hpi.sub hTpi).abs
  have hzero : Tendsto (fun r => |pSeq (φ r) k i - T (pSeq (φ r)) k i|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun r => hpSeq_bound (φ r) k i) ?_
    have hnat : Tendsto (fun r : ℕ => ((φ r : ℝ) + 1)) atTop atTop := by
      have : Tendsto (fun r : ℕ => ((φ r + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      simpa [Nat.cast_add] using this
    exact tendsto_const_nhds.div_atTop hnat
  have habs0 : |p k i - T p k i| = 0 := tendsto_nhds_unique hdiff_lim hzero
  linarith [abs_eq_zero.mp habs0]

/-- **Nash (1951) Symmetric Mixed Equilibrium Existence**:
For any continuous payoff vector `u : Δ^d → ℝ^{d+1}`, there exists `x ∈ Δ^d` such that
every pure action `i` yields at most the equilibrium payoff `∑ j, x j * u x j`. -/
theorem nash_symmetric_mixed_eq (d : ℕ)
    (u : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (hu_cont : ContinuousOn u (stdSimplex d)) :
    ∃ x ∈ stdSimplex d, ∀ i : Fin (d + 1), u x i ≤ ∑ j : Fin (d + 1), x j * u x j := by
  let payoff : (Fin (d + 1) → ℝ) → ℝ := fun x => ∑ j : Fin (d + 1), x j * u x j
  let gain : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x i => max 0 (u x i - payoff x)
  let T : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x i =>
    (x i + gain x i) / (1 + ∑ k : Fin (d + 1), gain x k)
  have hgain_nn : ∀ x i, 0 ≤ gain x i := fun _ _ => le_max_left _ _
  have hden_pos : ∀ x, 0 < 1 + ∑ k : Fin (d + 1), gain x k := fun x => by
    have : 0 ≤ ∑ k : Fin (d + 1), gain x k := Finset.sum_nonneg fun k _ => hgain_nn x k
    linarith
  have hpayoff_cont : ContinuousOn payoff (stdSimplex d) := by
    unfold payoff
    exact continuousOn_sum_finset Finset.univ (fun j x => x j * u x j) fun j _ =>
      (continuous_apply j).continuousOn.mul
        ((continuous_apply j).comp_continuousOn hu_cont)
  have hgain_cont : ∀ i, ContinuousOn (fun x => gain x i) (stdSimplex d) := fun i =>
    ContinuousOn.sup continuousOn_const
      (((continuous_apply i).comp_continuousOn hu_cont).sub hpayoff_cont)
  have hT_cont : ContinuousOn T (stdSimplex d) := by
    refine continuousOn_pi.mpr fun i => ContinuousOn.div ?_ ?_ (fun x _ => (hden_pos x).ne')
    · exact (continuous_apply i).continuousOn.add (hgain_cont i)
    · exact continuousOn_const.add
        (continuousOn_sum_finset Finset.univ (fun k x => gain x k) fun k _ => hgain_cont k)
  have hT_maps : MapsTo T (stdSimplex d) (stdSimplex d) := by
    intro x hx
    refine ⟨fun i => div_nonneg (add_nonneg (hx.1 i) (hgain_nn x i)) (hden_pos x).le, ?_⟩
    unfold T
    rw [← Finset.sum_div, Finset.sum_add_distrib, hx.2, div_self (hden_pos x).ne']
  obtain ⟨x, hx_mem, hx_fix⟩ := brouwer_stdSimplex d T hT_cont hT_maps
  have hsum_gain_zero : ∑ k : Fin (d + 1), gain x k = 0 := by
    by_contra hne
    have hSpos : 0 < ∑ k : Fin (d + 1), gain x k :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hgain_nn x k) (Ne.symm hne)
    have hfix_eq : ∀ i, x i * (∑ k : Fin (d + 1), gain x k) = gain x i := by
      intro i
      have hi := congrFun hx_fix i
      dsimp only [T] at hi
      rw [div_eq_iff (hden_pos x).ne'] at hi
      linarith
    have hpos_imp : ∀ i, 0 < x i → 0 < u x i - payoff x := by
      intro i hxi
      have hgpos : 0 < gain x i := by
        rw [← hfix_eq i]; exact mul_pos hxi hSpos
      dsimp only [gain] at hgpos
      exact (lt_max_iff.mp hgpos).resolve_left (lt_irrefl 0)
    have hex_pos : ∃ i₀ : Fin (d + 1), 0 < x i₀ := by
      by_contra hall; push Not at hall
      have h0 : ∀ i, x i = 0 := fun i => le_antisymm (hall i) (hx_mem.1 i)
      have := hx_mem.2; simp [h0] at this
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hsum_pos : 0 < ∑ i : Fin (d + 1), x i * (u x i - payoff x) := by
      apply Finset.sum_pos'
      · intro i _
        rcases eq_or_lt_of_le (hx_mem.1 i) with heq | hpos
        · rw [← heq, zero_mul]
        · exact (mul_pos hpos (hpos_imp i hpos)).le
      · exact ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (hpos_imp i₀ hi₀)⟩
    have hsum_zero : ∑ i : Fin (d + 1), x i * (u x i - payoff x) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx_mem.2, one_mul]
      change payoff x - payoff x = 0; ring
    linarith
  refine ⟨x, hx_mem, fun i => ?_⟩
  have hgi0 : gain x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hgain_nn x k)).mp hsum_gain_zero i (Finset.mem_univ i)
  have hle : u x i - payoff x ≤ 0 := by
    have : max 0 (u x i - payoff x) = 0 := hgi0
    exact (max_le_iff.mp this.le).2
  linarith

/-- **Product-Simplex Binwise Nash Existence**:
For any continuous payoff profile `u : prodSimplex K d → (Fin K → Fin (d + 1) → ℝ)`,
there exists `p ∈ prodSimplex K d` such that in every bin `k`, every pure action `i` yields
at most the bin's mixed payoff `∑ j, p k j * u p k j`. -/
theorem nash_prod_stdSimplex (K d : ℕ)
    (u : (Fin K → Fin (d + 1) → ℝ) → Fin K → Fin (d + 1) → ℝ)
    (hu_cont : ContinuousOn u (prodSimplex K d)) :
    ∃ p ∈ prodSimplex K d,
      ∀ k : Fin K, ∀ i : Fin (d + 1),
        u p k i ≤ ∑ j : Fin (d + 1), p k j * u p k j := by
  let payoff : (Fin K → Fin (d + 1) → ℝ) → Fin K → ℝ :=
    fun p k => ∑ j : Fin (d + 1), p k j * u p k j
  let gain : (Fin K → Fin (d + 1) → ℝ) → Fin K → Fin (d + 1) → ℝ :=
    fun p k i => max 0 (u p k i - payoff p k)
  let T : (Fin K → Fin (d + 1) → ℝ) → Fin K → Fin (d + 1) → ℝ :=
    fun p k i => (p k i + gain p k i) / (1 + ∑ r : Fin (d + 1), gain p k r)
  have hgain_nn : ∀ p k i, 0 ≤ gain p k i := fun _ _ _ => le_max_left _ _
  have hden_pos : ∀ p k, 0 < 1 + ∑ r : Fin (d + 1), gain p k r := fun p k => by
    have : 0 ≤ ∑ r : Fin (d + 1), gain p k r := Finset.sum_nonneg fun r _ => hgain_nn p k r
    linarith
  have hu_comp : ∀ k i, ContinuousOn (fun p => u p k i) (prodSimplex K d) := fun k i =>
    (continuous_apply i).comp_continuousOn ((continuous_apply k).comp_continuousOn hu_cont)
  have hcoord : ∀ k i, ContinuousOn (fun p : Fin K → Fin (d + 1) → ℝ => p k i) (prodSimplex K d) :=
    fun k i => ((continuous_apply i).comp
      (continuous_apply (A := fun _ : Fin K => Fin (d + 1) → ℝ) k)).continuousOn
  have hpayoff_cont : ∀ k, ContinuousOn (fun p => payoff p k) (prodSimplex K d) := fun k => by
    unfold payoff
    exact continuousOn_sum_finset Finset.univ (fun j p => p k j * u p k j) fun j _ =>
      (hcoord k j).mul (hu_comp k j)
  have hgain_cont : ∀ k i, ContinuousOn (fun p => gain p k i) (prodSimplex K d) := fun k i =>
    ContinuousOn.sup continuousOn_const ((hu_comp k i).sub (hpayoff_cont k))
  have hT_cont : ContinuousOn T (prodSimplex K d) := by
    refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun i =>
      ContinuousOn.div ?_ ?_ (fun p _ => (hden_pos p k).ne')
    · exact (hcoord k i).add (hgain_cont k i)
    · exact continuousOn_const.add
        (continuousOn_sum_finset Finset.univ (fun r p => gain p k r) fun r _ => hgain_cont k r)
  have hT_maps : MapsTo T (prodSimplex K d) (prodSimplex K d) := by
    intro p hp k
    refine ⟨fun i => div_nonneg (add_nonneg ((hp k).1 i) (hgain_nn p k i)) (hden_pos p k).le, ?_⟩
    unfold T
    rw [← Finset.sum_div, Finset.sum_add_distrib, (hp k).2, div_self (hden_pos p k).ne']
  obtain ⟨p, hp_mem, hp_fix⟩ := brouwer_prod_stdSimplex K d T hT_cont hT_maps
  refine ⟨p, hp_mem, fun k i => ?_⟩
  have hsum_gain_zero : ∑ r : Fin (d + 1), gain p k r = 0 := by
    by_contra hne
    have hSpos : 0 < ∑ r : Fin (d + 1), gain p k r :=
      lt_of_le_of_ne (Finset.sum_nonneg fun r _ => hgain_nn p k r) (Ne.symm hne)
    have hfix_eq : ∀ j, p k j * (∑ r : Fin (d + 1), gain p k r) = gain p k j := by
      intro j
      have hj := congrFun (congrFun hp_fix k) j
      dsimp only [T] at hj
      rw [div_eq_iff (hden_pos p k).ne'] at hj
      linarith
    have hpos_imp : ∀ j, 0 < p k j → 0 < u p k j - payoff p k := by
      intro j hpj
      have hgpos : 0 < gain p k j := by rw [← hfix_eq j]; exact mul_pos hpj hSpos
      exact (lt_max_iff.mp hgpos).resolve_left (lt_irrefl 0)
    have hex_pos : ∃ j₀ : Fin (d + 1), 0 < p k j₀ := by
      by_contra hall; push Not at hall
      have h0 : ∀ j, p k j = 0 := fun j => le_antisymm (hall j) ((hp_mem k).1 j)
      have := (hp_mem k).2; simp [h0] at this
    obtain ⟨j₀, hj₀⟩ := hex_pos
    have hsum_pos : 0 < ∑ j : Fin (d + 1), p k j * (u p k j - payoff p k) := by
      apply Finset.sum_pos'
      · intro j _
        rcases eq_or_lt_of_le ((hp_mem k).1 j) with heq | hpos
        · rw [← heq, zero_mul]
        · exact (mul_pos hpos (hpos_imp j hpos)).le
      · exact ⟨j₀, Finset.mem_univ _, mul_pos hj₀ (hpos_imp j₀ hj₀)⟩
    have hsum_zero : ∑ j : Fin (d + 1), p k j * (u p k j - payoff p k) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp_mem k).2, one_mul]
      change payoff p k - payoff p k = 0; ring
    linarith
  have hgi0 : gain p k i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hgain_nn p k r)).mp
      hsum_gain_zero i (Finset.mem_univ i)
  have hle : u p k i - payoff p k ≤ 0 := (max_le_iff.mp hgi0.le).2
  linarith

end SpernerBrouwerNash

/-!
## Part 2: General SR Existence (Proposition 2 & Proposition 1)
-/

section GeneralSRExistence

/-! ### Uniform Lipschitz Estimates for `poolAvg`, `alloc`, and `surplus` -/

private lemma abs_pow_sub_pow_le {k : ℕ} {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hident : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hident]
    have hxk : |x ^ k| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hx0 k)]
      exact pow_le_one₀ hx0 hx1
    have hyabs : |y| ≤ 1 := by rwa [abs_of_nonneg hy0]
    calc |(x - y) * x ^ k + y * (x ^ k - y ^ k)|
        ≤ |(x - y) * x ^ k| + |y * (x ^ k - y ^ k)| := abs_add_le _ _
      _ = |x - y| * |x ^ k| + |y| * |x ^ k - y ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ |x - y| * 1 + 1 * ((k : ℝ) * |x - y|) :=
          add_le_add (mul_le_mul_of_nonneg_left hxk (abs_nonneg _))
            (mul_le_mul hyabs ih (abs_nonneg _) zero_le_one)
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

private lemma abs_poolAvg_sub_poolAvg_le {n : ℕ} (hn : 1 ≤ n)
    {x₁ x₂ y₁ y₂ δ : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1) (hx₂0 : 0 ≤ x₂) (hx₂1 : x₂ ≤ 1)
    (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1) (hy₂0 : 0 ≤ y₂) (hy₂1 : y₂ ≤ 1)
    (hx : |x₁ - x₂| ≤ δ) (hy : |y₁ - y₂| ≤ δ) :
    |poolAvg n x₁ y₁ - poolAvg n x₂ y₂| ≤ ((n : ℝ) - 1) * δ := by
  rw [poolAvg_eq_sum n hn, poolAvg_eq_sum n hn, ← sub_div, ← Finset.sum_sub_distrib]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
  calc |∑ k ∈ Finset.range n, (x₁ ^ k * y₁ ^ (n - 1 - k) - x₂ ^ k * y₂ ^ (n - 1 - k))|
      ≤ ∑ k ∈ Finset.range n, |x₁ ^ k * y₁ ^ (n - 1 - k) - x₂ ^ k * y₂ ^ (n - 1 - k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, ((n : ℝ) - 1) * δ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        have hsplit : x₁ ^ k * y₁ ^ (n - 1 - k) - x₂ ^ k * y₂ ^ (n - 1 - k) =
            (x₁ ^ k - x₂ ^ k) * y₁ ^ (n - 1 - k) + x₂ ^ k * (y₁ ^ (n - 1 - k) - y₂ ^ (n - 1 - k)) := by
          ring
        rw [hsplit]
        have hy₁_le : |y₁ ^ (n - 1 - k)| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg hy₁0 _)]; exact pow_le_one₀ hy₁0 hy₁1
        have hx₂_le : |x₂ ^ k| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg hx₂0 _)]; exact pow_le_one₀ hx₂0 hx₂1
        calc |(x₁ ^ k - x₂ ^ k) * y₁ ^ (n - 1 - k) + x₂ ^ k * (y₁ ^ (n - 1 - k) - y₂ ^ (n - 1 - k))|
            ≤ |(x₁ ^ k - x₂ ^ k) * y₁ ^ (n - 1 - k)| + |x₂ ^ k * (y₁ ^ (n - 1 - k) - y₂ ^ (n - 1 - k))| :=
              abs_add_le _ _
          _ = |x₁ ^ k - x₂ ^ k| * |y₁ ^ (n - 1 - k)| + |x₂ ^ k| * |y₁ ^ (n - 1 - k) - y₂ ^ (n - 1 - k)| := by
              rw [abs_mul, abs_mul]
          _ ≤ ((k : ℝ) * δ) * 1 + 1 * (((n - 1 - k : ℕ) : ℝ) * δ) := by
              apply add_le_add
              · exact mul_le_mul ((abs_pow_sub_pow_le hx₁0 hx₁1 hx₂0 hx₂1).trans
                  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k))) hy₁_le (abs_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg k) (le_trans (abs_nonneg _) hx))
              · exact mul_le_mul hx₂_le ((abs_pow_sub_pow_le hy₁0 hy₁1 hy₂0 hy₂1).trans
                  (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))) (abs_nonneg _) zero_le_one
          _ = ((n : ℝ) - 1) * δ := by
              have hcast : (k : ℝ) + ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 := by
                have h1 : k + (n - 1 - k) = n - 1 := by omega
                have h2 : ((k + (n - 1 - k) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
                rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2
                exact h2
              rw [← hcast]; ring
    _ = ((n : ℝ) - 1) * δ * n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma abs_alloc_sub_alloc_le (M : Market) (mech : HierarchicalMech)
    {F₁ F₂ : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hF₁ : ∀ v ≤ 1, F₁ v ∈ Icc (0 : ℝ) 1) (hF₂ : ∀ v ≤ 1, F₂ v ∈ Icc (0 : ℝ) 1)
    (hdiff : ∀ v ≤ 1, |F₁ v - F₂ v| ≤ δ) {v : ℝ} (hv : v ≤ 1) :
    |alloc M mech F₁ v - alloc M mech F₂ v| ≤ ((M.n : ℝ) - 1) * δ := by
  unfold alloc
  split_ifs with hvr
  · rw [sub_self, abs_zero]
    exact mul_nonneg M.n_sub_one_pos_real.le hδ
  · cases hfind : mech.pools.find? (fun I => decide (I.α < v ∧ v < I.β)) with
    | none =>
      have hcast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
      calc |(F₁ v) ^ (M.n - 1) - (F₂ v) ^ (M.n - 1)|
          ≤ ((M.n - 1 : ℕ) : ℝ) * |F₁ v - F₂ v| :=
            abs_pow_sub_pow_le (hF₁ v hv).1 (hF₁ v hv).2 (hF₂ v hv).1 (hF₂ v hv).2
        _ = ((M.n : ℝ) - 1) * |F₁ v - F₂ v| := by rw [hcast]
        _ ≤ ((M.n : ℝ) - 1) * δ := mul_le_mul_of_nonneg_left (hdiff v hv) M.n_sub_one_pos_real.le
    | some I =>
      have hI := List.mem_of_find?_eq_some hfind
      have hβ1 : I.β ≤ 1 := (mech.hpools_in I hI).2
      have hα1 : I.α ≤ 1 := I.hαβ.le.trans hβ1
      exact abs_poolAvg_sub_poolAvg_le (by have := M.hn; omega)
        (hF₁ I.α hα1).1 (hF₁ I.α hα1).2 (hF₂ I.α hα1).1 (hF₂ I.α hα1).2
        (hF₁ I.β hβ1).1 (hF₁ I.β hβ1).2 (hF₂ I.β hβ1).1 (hF₂ I.β hβ1).2
        (hdiff I.α hα1) (hdiff I.β hβ1)

private lemma abs_surplus_sub_surplus_le (M : Market) (mech : HierarchicalMech)
    {F₁ F₂ : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmono₁ : MonotoneOn F₁ (Iic 1)) (hmono₂ : MonotoneOn F₂ (Iic 1))
    (hF₁ : ∀ v ≤ 1, F₁ v ∈ Icc (0 : ℝ) 1) (hF₂ : ∀ v ≤ 1, F₂ v ∈ Icc (0 : ℝ) 1)
    (hdiff : ∀ v ≤ 1, |F₁ v - F₂ v| ≤ δ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |surplus M mech F₁ v - surplus M mech F₂ v| ≤ ((M.n : ℝ) - 1) * δ := by
  unfold surplus
  have h1 := alloc_intervalIntegrable M mech F₁ hmono₁ (fun u hu => (hF₁ u hu).1) (u := 0) (v := v) (by linarith) hv1
  have h2 := alloc_intervalIntegrable M mech F₂ hmono₂ (fun u hu => (hF₂ u hu).1) (u := 0) (v := v) (by linarith) hv1
  rw [← intervalIntegral.integral_sub h1 h2]
  calc |∫ u in (0 : ℝ)..v, (alloc M mech F₁ u - alloc M mech F₂ u)|
      ≤ ∫ u in (0 : ℝ)..v, |alloc M mech F₁ u - alloc M mech F₂ u| :=
        intervalIntegral.abs_integral_le_integral_abs hv0
    _ ≤ ∫ _ in (0 : ℝ)..v, ((M.n : ℝ) - 1) * δ := by
        apply intervalIntegral.integral_mono_on hv0 (h1.sub h2).abs intervalIntegrable_const
        intro u hu
        exact abs_alloc_sub_alloc_le M mech hδ hF₁ hF₂ hdiff (hu.2.trans hv1)
    _ = v * (((M.n : ℝ) - 1) * δ) := by simp; ring
    _ ≤ 1 * (((M.n : ℝ) - 1) * δ) :=
        mul_le_mul_of_nonneg_right hv1 (mul_nonneg M.n_sub_one_pos_real.le hδ)
    _ = ((M.n : ℝ) - 1) * δ := one_mul _

private lemma abs_surplus_sub_le (M : Market) (mech : HierarchicalMech)
    {Fj : ℝ → ℝ} (hmono : MonotoneOn Fj (Iic 1))
    (hFj : ∀ v ≤ 1, Fj v ∈ Icc (0 : ℝ) 1) {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    |surplus M mech Fj v - surplus M mech Fj u| ≤ |v - u| := by
  rcases le_total u v with huv | hvu
  · rw [surplus_sub M mech Fj hmono (fun x hx => (hFj x hx).1) hu hv]
    have hnn : 0 ≤ ∫ t in u..v, alloc M mech Fj t :=
      intervalIntegral.integral_nonneg huv fun t ht =>
        alloc_nonneg M mech Fj (fun x hx => (hFj x hx).1) (ht.2.trans hv)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr huv)]
    calc ∫ t in u..v, alloc M mech Fj t
        ≤ ∫ _ in u..v, (1 : ℝ) := intervalIntegral.integral_mono_on huv
          (alloc_intervalIntegrable M mech Fj hmono (fun x hx => (hFj x hx).1) hu hv)
          intervalIntegrable_const
          (fun t ht => alloc_le_one M mech Fj (fun x hx => (hFj x hx).1)
            (fun x hx => (hFj x hx).2) (ht.2.trans hv))
      _ = v - u := by simp
  · rw [abs_sub_comm, abs_sub_comm v u,
      surplus_sub M mech Fj hmono (fun x hx => (hFj x hx).1) hv hu]
    have hnn : 0 ≤ ∫ t in v..u, alloc M mech Fj t :=
      intervalIntegral.integral_nonneg hvu fun t ht =>
        alloc_nonneg M mech Fj (fun x hx => (hFj x hx).1) (ht.2.trans hu)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hvu)]
    calc ∫ t in v..u, alloc M mech Fj t
        ≤ ∫ _ in v..u, (1 : ℝ) := intervalIntegral.integral_mono_on hvu
          (alloc_intervalIntegrable M mech Fj hmono (fun x hx => (hFj x hx).1) hv hu)
          intervalIntegrable_const
          (fun t ht => alloc_le_one M mech Fj (fun x hx => (hFj x hx).1)
            (fun x hx => (hFj x hx).2) (ht.2.trans hu))
      _ = u - v := by simp

/-! ### Integration-by-Parts Identity for Visit-Weighted Surplus -/

private lemma effDist_lipschitzOn (M : Market) (θ : VisitStrategy M) (j : Fin M.m)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ v ≤ 1, M.f v ≤ B) :
    LipschitzOnWith ⟨B, hB0⟩ (effDist M θ j) (Iic 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have h1 := effDist_le_F_diff θ j hxy hy
    have h2 : M.F y - M.F x ≤ B * (y - x) := by
      rw [← M.integral_f hx hy]
      calc ∫ t in x..y, M.f t
          ≤ ∫ _ in x..y, B := intervalIntegral.integral_mono_on hxy
            (M.f_intervalIntegrable hx hy) intervalIntegrable_const
            (fun t ht => hB t (ht.2.trans hy))
        _ = B * (y - x) := by simp [mul_comm]
    rw [abs_sub_comm, abs_of_nonneg h1.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    change effDist M θ j y - effDist M θ j x ≤ B * (y - x)
    linarith [h1.2]
  · have h1 := effDist_le_F_diff θ j hyx hx
    have h2 : M.F x - M.F y ≤ B * (x - y) := by
      rw [← M.integral_f hy hx]
      calc ∫ t in y..x, M.f t
          ≤ ∫ _ in y..x, B := intervalIntegral.integral_mono_on hyx
            (M.f_intervalIntegrable hy hx) intervalIntegrable_const
            (fun t ht => hB t (ht.2.trans hx))
        _ = B * (x - y) := by simp [mul_comm]
    rw [abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.mpr hyx)]
    change effDist M θ j x - effDist M θ j y ≤ B * (x - y)
    linarith [h1.2]

private lemma surplus_lipschitzOn (M : Market) (mech : HierarchicalMech)
    {Fj : ℝ → ℝ} (hmono : MonotoneOn Fj (Iic 1)) (hFj : ∀ v ≤ 1, Fj v ∈ Icc (0 : ℝ) 1) :
    LipschitzOnWith 1 (surplus M mech Fj) (Iic 1) := by
  intro x hx y hy
  rw [edist_dist, edist_dist]
  have hle : dist (surplus M mech Fj x) (surplus M mech Fj y) ≤ dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_surplus_sub_le M mech hmono hFj hy hx
  simpa using ENNReal.ofReal_le_ofReal hle

/-- Integration-by-parts identity for visit-weighted surplus:
`∫_a^1 s_j(v) θ_j(v) f(v) dv = s_j(1) - s_j(a) F_j(a) - ∫_a^1 x_j(v) F_j(v) dv`. -/
lemma integral_surplus_mul_visit_eq (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) :
    ∫ v in M.a..1, surplus M mech (effDist M θ j) v * (θ.θ j v * M.f v) =
      surplus M mech (effDist M θ j) 1 -
      surplus M mech (effDist M θ j) M.a * effDist M θ j M.a -
      ∫ v in M.a..1, alloc M mech (effDist M θ j) v * effDist M θ j v := by
  obtain ⟨B, hBpos, hB⟩ := M.f_bddAbove
  let Fj := effDist M θ j
  let s := surplus M mech Fj
  have hFj_Icc : ∀ v ≤ 1, Fj v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨effDist_nonneg θ j hv, effDist_le_one θ j hv⟩
  have hsub_uIcc : uIcc M.a 1 ⊆ Iic 1 := by
    rw [uIcc_of_le M.ha1.le]; exact Icc_subset_Iic_self
  have hs_ac : AbsolutelyContinuousOnInterval s M.a 1 :=
    ((surplus_lipschitzOn M mech (vs_effDist_monotoneOn θ j) hFj_Icc).mono hsub_uIcc).absolutelyContinuousOnInterval
  have hF_ac : AbsolutelyContinuousOnInterval Fj M.a 1 :=
    ((effDist_lipschitzOn M θ j hBpos.le hB).mono hsub_uIcc).absolutelyContinuousOnInterval
  have hibp := hs_ac.integral_mul_deriv_eq_deriv_mul hF_ac
  -- Replace `deriv Fj v = θ_j(v) * f(v)` a.e. on `uIoc M.a 1`
  have hderivF_ae : ∀ᵐ v ∂volume, v ∈ uIoc M.a 1 → deriv Fj v = θ.θ j v * M.f v := by
    have hld := (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).ae_hasDerivAt_integral
    have hne1 : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := by simp [ae_iff]
    filter_upwards [hld, hne1] with v hv hv1 hmem
    rw [uIoc_of_le M.ha1.le] at hmem
    have hv_open : v ∈ Ioo M.a 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hv1⟩
    have h1 : HasDerivAt (fun x => Fj M.a + ∫ t in M.a..x, θ.θ j t * M.f t)
        (θ.θ j v * M.f v) v :=
      (hv (by rw [uIcc_of_le M.ha1.le]; exact Ioo_subset_Icc_self hv_open) M.a
        (by rw [uIcc_of_le M.ha1.le]; exact left_mem_Icc.mpr M.ha1.le)).const_add (Fj M.a)
    have hev : (fun x => Fj M.a + ∫ t in M.a..x, θ.θ j t * M.f t) =ᶠ[𝓝 v] Fj := by
      filter_upwards [isOpen_Ioo.mem_nhds hv_open] with x hx
      have hsub := effDist_sub θ j M.ha1.le hx.2.le
      change Fj M.a + ∫ t in M.a..x, θ.θ j t * M.f t = Fj x
      linarith
    exact (h1.congr_of_eventuallyEq hev.symm).deriv
  -- Replace `deriv s v = alloc M mech Fj v` a.e. on `uIoc M.a 1`
  have hderivs_ae : ∀ᵐ v ∂volume, v ∈ uIoc M.a 1 → deriv s v = alloc M mech Fj v := by
    have hint01 := alloc_intervalIntegrable M mech Fj (vs_effDist_monotoneOn θ j)
      (fun u hu => (hFj_Icc u hu).1) (by linarith : (0 : ℝ) ≤ 1) le_rfl
    have hld := hint01.ae_hasDerivAt_integral
    filter_upwards [hld] with v hv hmem
    rw [uIoc_of_le M.ha1.le] at hmem
    have hv01 : v ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨M.ha0.trans hmem.1.le, hmem.2⟩
    have h0_mem : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one
    exact (hv hv01 0 h0_mem).deriv
  have hLHS : ∫ v in M.a..1, s v * (θ.θ j v * M.f v) = ∫ v in M.a..1, s v * deriv Fj v := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderivF_ae] with v hv hmem
    rw [hv hmem]
  have hRHS : ∫ v in M.a..1, deriv s v * Fj v = ∫ v in M.a..1, alloc M mech Fj v * Fj v := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderivs_ae] with v hv hmem
    rw [hv hmem]
  rw [hLHS, hibp, hRHS]
  have hF1 : Fj 1 = 1 := vs_effDist_one θ j
  rw [hF1, mul_one]

/-! ### Uniform-Bin Discretization and Approximate SR Strategies -/

/-- `k`-th grid endpoint `a + k * (1 - a) / (K + 1)` of the `(K + 1)`-bin uniform partition of `[a, 1]`. -/
private noncomputable def binPt (M : Market) (K k : ℕ) : ℝ :=
  M.a + (k : ℝ) * ((1 - M.a) / ((K : ℝ) + 1))

private lemma binPt_zero (M : Market) (K : ℕ) : binPt M K 0 = M.a := by
  simp [binPt]

private lemma binPt_top (M : Market) (K : ℕ) : binPt M K (K + 1) = 1 := by
  unfold binPt
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  push_cast
  field_simp [hpos.ne']
  ring

private lemma binPt_mono (M : Market) (K : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    binPt M K k₁ ≤ binPt M K k₂ := by
  unfold binPt
  have hstep : 0 ≤ (1 - M.a) / ((K : ℝ) + 1) := div_nonneg (by linarith [M.ha1]) (by positivity)
  have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hk hstep]

private lemma binPt_strictMono (M : Market) (K : ℕ) {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    binPt M K k₁ < binPt M K k₂ := by
  unfold binPt
  have hstep : 0 < (1 - M.a) / ((K : ℝ) + 1) := div_pos (by linarith [M.ha1]) (by positivity)
  have hk : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast h
  linarith [mul_lt_mul_of_pos_right hk hstep]

private lemma binPt_le_one (M : Market) (K k : ℕ) (hk : k ≤ K + 1) :
    binPt M K k ≤ 1 := by
  rw [← binPt_top M K]; exact binPt_mono M K hk

private lemma binPt_ge_a (M : Market) (K k : ℕ) : M.a ≤ binPt M K k := by
  rw [← binPt_zero M K]; exact binPt_mono M K (Nat.zero_le k)

/-- `k`-th bin interval in the `(K + 1)`-bin partition of `[a, 1]`. -/
private noncomputable def binSet (M : Market) (K : ℕ) (k : Fin (K + 1)) : Set ℝ :=
  if k.val < K then Ico (binPt M K k.val) (binPt M K (k.val + 1))
  else Icc (binPt M K k.val) 1

private lemma binSet_measurable (M : Market) (K : ℕ) (k : Fin (K + 1)) :
    MeasurableSet (binSet M K k) := by
  unfold binSet; split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private lemma binSet_disjoint (M : Market) (K : ℕ) {k₁ k₂ : Fin (K + 1)} (hne : k₁ ≠ k₂) :
    Disjoint (binSet M K k₁) (binSet M K k₂) := by
  wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
  · exact (this hne.symm (by
      have : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h); omega)).symm
  rw [Set.disjoint_left]
  intro v hv1 hv2
  have hk1 : k₁.val < K := by have := k₂.isLt; omega
  simp only [binSet, hk1, ↓reduceIte, mem_Ico] at hv1
  have hv2_ge : binPt M K k₂.val ≤ v := by
    unfold binSet at hv2; split_ifs at hv2
    · exact hv2.1
    · exact hv2.1
  have hle : binPt M K (k₁.val + 1) ≤ binPt M K k₂.val := binPt_mono M K (by omega)
  linarith [hv1.2]

private lemma binSet_exists_unique (M : Market) (K : ℕ) {v : ℝ} (hv : v ∈ Icc M.a 1) :
    ∃! k : Fin (K + 1), v ∈ binSet M K k := by
  have hex : ∃ k : Fin (K + 1), v ∈ binSet M K k := by
    by_contra hnone
    push Not at hnone
    -- By induction on `r ≤ K + 1`, show `binPt M K r ≤ v` for all `r ≤ K` and finally contradiction
    have hge : ∀ r : ℕ, r ≤ K → binPt M K r ≤ v := by
      intro r hr
      induction r with
      | zero => rw [binPt_zero]; exact hv.1
      | succ r ih =>
        have hr_le : r ≤ K := by omega
        have hprev := ih hr_le
        have hnot := hnone ⟨r, by omega⟩
        have hr_lt : r < K := by omega
        simp only [binSet, hr_lt, ↓reduceIte, mem_Ico, not_and, not_lt] at hnot
        exact hnot hprev
    have hK := hge K le_rfl
    have hnotK := hnone ⟨K, Nat.lt_succ_self K⟩
    simp only [binSet, lt_self_iff_false, ↓reduceIte, mem_Icc] at hnotK
    exact hnotK ⟨hK, hv.2⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun k' hk' => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (binSet_disjoint M K hne) hk' hk

private lemma Ioo_subset_binSet (M : Market) (K : ℕ) (k : Fin (K + 1)) :
    Ioo (binPt M K k.val) (binPt M K (k.val + 1)) ⊆ binSet M K k := by
  intro v hv
  unfold binSet
  split_ifs with hlt
  · exact ⟨hv.1.le, hv.2⟩
  · have hkeq : k.val = K := by have := k.isLt; omega
    refine ⟨hv.1.le, ?_⟩
    have : binPt M K (k.val + 1) = 1 := by rw [hkeq, binPt_top]
    linarith [hv.2]

/-- Piecewise-constant visit strategy on the `(K + 1)` uniform bins of `[a, 1]`. -/
private noncomputable def piecewiseStrat (M : Market) (K : ℕ)
    (p : Fin (K + 1) → Fin M.m → ℝ)
    (hp_nn : ∀ k j, 0 ≤ p k j)
    (hp_sum : ∀ k, ∑ j : Fin M.m, p k j = 1) : VisitStrategy M where
  θ j v :=
    if v ∈ Icc M.a 1 then
      ∑ k : Fin (K + 1), (binSet M K k).indicator (fun _ => p k j) v
    else 1 / (M.m : ℝ)
  hmeas j := by
    refine Measurable.ite measurableSet_Icc ?_ measurable_const
    exact Finset.measurable_sum Finset.univ fun k _ =>
      measurable_const.indicator (binSet_measurable M K k)
  hnonneg j v := by
    split_ifs
    · exact Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => hp_nn k j) v
    · exact div_nonneg zero_le_one M.m_pos_real.le
  hsum v hv := by
    simp only [hv, ↓reduceIte]
    obtain ⟨k₀, hk₀, huniq⟩ := binSet_exists_unique M K hv
    have hval : ∀ j : Fin M.m,
        ∑ k : Fin (K + 1), (binSet M K k).indicator (fun _ => p k j) v = p k₀ j := by
      intro j
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hk₀ _
      · intro k _ hne
        exact Set.indicator_of_notMem (fun hmem => hne (huniq k hmem)) _
      · intro h; exact absurd (Finset.mem_univ k₀) h
    simp_rw [hval]
    exact hp_sum k₀

private lemma piecewiseStrat_eq_on_bin (M : Market) (K : ℕ)
    (p : Fin (K + 1) → Fin M.m → ℝ)
    (hp_nn : ∀ k j, 0 ≤ p k j) (hp_sum : ∀ k, ∑ j : Fin M.m, p k j = 1)
    (k : Fin (K + 1)) (j : Fin M.m) {v : ℝ}
    (hv : v ∈ Ioo (binPt M K k.val) (binPt M K (k.val + 1))) :
    (piecewiseStrat M K p hp_nn hp_sum).θ j v = p k j := by
  have hv_Icc : v ∈ Icc M.a 1 :=
    ⟨(binPt_ge_a M K k.val).trans hv.1.le, hv.2.le.trans (binPt_le_one M K (k.val + 1) (by omega))⟩
  have hmem : v ∈ binSet M K k := Ioo_subset_binSet M K k hv
  simp only [piecewiseStrat, hv_Icc, ↓reduceIte]
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hmem _
  · intro k' _ hne
    exact Set.indicator_of_notMem
      (fun hmem' => Set.disjoint_left.mp (binSet_disjoint M K hne) hmem' hmem) _
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma integral_split_bins (M : Market) (K : ℕ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume M.a 1) :
    ∫ v in M.a..1, g v =
      ∑ k : Fin (K + 1), ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), g v := by
  have hrec : ∀ r : ℕ, r ≤ K + 1 →
      ∫ v in M.a..(binPt M K r), g v =
        ∑ k ∈ Finset.range r, ∫ v in (binPt M K k)..(binPt M K (k + 1)), g v := by
    intro r hr
    induction r with
    | zero => simp [binPt_zero]
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hsub1 : uIcc M.a (binPt M K r) ⊆ uIcc M.a 1 := by
        rw [uIcc_of_le (binPt_ge_a M K r), uIcc_of_le M.ha1.le]
        exact Icc_subset_Icc_right (binPt_le_one M K r (by omega))
      have hsub2 : uIcc (binPt M K r) (binPt M K (r + 1)) ⊆ uIcc M.a 1 := by
        rw [uIcc_of_le (binPt_mono M K (Nat.le_succ r)), uIcc_of_le M.ha1.le]
        exact Icc_subset_Icc (binPt_ge_a M K r) (binPt_le_one M K (r + 1) hr)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg.mono_set hsub1) (hg.mono_set hsub2)).symm
  have hfull := hrec (K + 1) le_rfl
  rw [binPt_top] at hfull
  rw [hfull, ← Fin.sum_univ_eq_sum_range]

private lemma effDist_piecewiseStrat_eq (M : Market) (K : ℕ)
    (p : Fin (K + 1) → Fin M.m → ℝ)
    (hp_nn : ∀ k j, 0 ≤ p k j) (hp_sum : ∀ k, ∑ j : Fin M.m, p k j = 1)
    (j : Fin M.m) {v : ℝ} (hv : v ≤ 1) :
    effDist M (piecewiseStrat M K p hp_nn hp_sum) j v =
      1 - ∑ k : Fin (K + 1),
        p k j * (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val))) := by
  let θ := piecewiseStrat M K p hp_nn hp_sum
  change 1 - ∫ u in v..1, θ.θ j u * M.f u = _
  congr 1
  -- First reduce `∫ u in v..1` to `∫ u in (max v M.a)..1`
  have hv_max : ∫ u in v..1, θ.θ j u * M.f u = ∫ u in (max v M.a)..1, θ.θ j u * M.f u := by
    by_cases hva : v ≤ M.a
    · rw [max_eq_right hva]
      have h0 : ∫ u in v..M.a, θ.θ j u * M.f u = 0 := by
        have hcongr : ∫ u in v..M.a, θ.θ j u * M.f u = ∫ _ in v..M.a, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          have hne : ∀ᵐ t ∂volume, t ≠ M.a := by simp [ae_iff, measure_singleton]
          filter_upwards [hne] with t ht hmem
          rw [uIoc_of_le hva] at hmem
          rw [M.hf_below t (lt_of_le_of_ne hmem.2 ht), mul_zero]
        rw [hcongr]; simp
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (θ.mul_f_intervalIntegrable j hv M.ha1.le)
        (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl)
      linarith
    · rw [max_eq_left (le_of_not_ge hva)]
  rw [hv_max]
  let x := max v M.a
  have hxa : M.a ≤ x := le_max_right _ _
  have hx1 : x ≤ 1 := max_le hv M.ha1.le
  -- Split `∫ u in x..1` over the clipped bins `[max x (binPt k), max x (binPt (k+1))]`
  have hsplit : ∀ r : ℕ, r ≤ K + 1 →
      ∫ u in x..(max x (binPt M K r)), θ.θ j u * M.f u =
        ∑ k ∈ Finset.range r,
          ∫ u in (max x (binPt M K k))..(max x (binPt M K (k + 1))), θ.θ j u * M.f u := by
    intro r hr
    induction r with
    | zero =>
      rw [binPt_zero, max_eq_left hxa, intervalIntegral.integral_same]
      simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have h1 := θ.mul_f_intervalIntegrable j (u := x) (v := max x (binPt M K r)) hx1
        (max_le hx1 (binPt_le_one M K r (by omega)))
      have h2 := θ.mul_f_intervalIntegrable j (u := max x (binPt M K r))
        (v := max x (binPt M K (r + 1))) (max_le hx1 (binPt_le_one M K r (by omega)))
        (max_le hx1 (binPt_le_one M K (r + 1) hr))
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hfull := hsplit (K + 1) le_rfl
  rw [binPt_top, max_eq_right hx1] at hfull
  rw [hfull, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmax_k : max x (binPt M K k.val) = max v (binPt M K k.val) := by
    dsimp only [x]
    rw [max_assoc, max_eq_right (binPt_ge_a M K k.val)]
  have hmax_k1 : max x (binPt M K (k.val + 1)) = max v (binPt M K (k.val + 1)) := by
    dsimp only [x]
    rw [max_assoc, max_eq_right (binPt_ge_a M K (k.val + 1))]
  rw [hmax_k, hmax_k1]
  have hle : max v (binPt M K k.val) ≤ max v (binPt M K (k.val + 1)) :=
    max_le_max_left v (binPt_mono M K (Nat.le_succ _))
  have hcongr : ∫ u in (max v (binPt M K k.val))..(max v (binPt M K (k.val + 1))), θ.θ j u * M.f u =
      ∫ u in (max v (binPt M K k.val))..(max v (binPt M K (k.val + 1))), p k j * M.f u := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t ∂volume, t ≠ max v (binPt M K (k.val + 1)) := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le hle] at hmem
    have ht_lt : t < binPt M K (k.val + 1) := by
      have h1 : t < max v (binPt M K (k.val + 1)) := lt_of_le_of_ne hmem.2 ht
      have h2 : binPt M K k.val < t := lt_of_le_of_lt (le_max_right _ _) hmem.1
      have h3 : v < t := lt_of_le_of_lt (le_max_left _ _) hmem.1
      rcases max_cases v (binPt M K (k.val + 1)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · linarith
      · linarith
    have ht_gt : binPt M K k.val < t := lt_of_le_of_lt (le_max_right _ _) hmem.1
    rw [piecewiseStrat_eq_on_bin M K p hp_nn hp_sum k j ⟨ht_gt, ht_lt⟩]
  rw [hcongr, intervalIntegral.integral_const_mul,
      M.integral_f (max_le hv (binPt_le_one M K k.val (by omega)))
        (max_le hv (binPt_le_one M K (k.val + 1) (by omega)))]

private lemma abs_effDist_piecewiseStrat_sub_le (M : Market) (K : ℕ)
    (p q : Fin (K + 1) → Fin M.m → ℝ)
    (hp_nn : ∀ k j, 0 ≤ p k j) (hp_sum : ∀ k, ∑ j : Fin M.m, p k j = 1)
    (hq_nn : ∀ k j, 0 ≤ q k j) (hq_sum : ∀ k, ∑ j : Fin M.m, q k j = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hpq : ∀ k j, |p k j - q k j| ≤ δ)
    (j : Fin M.m) {v : ℝ} (hv : v ≤ 1) :
    |effDist M (piecewiseStrat M K p hp_nn hp_sum) j v -
      effDist M (piecewiseStrat M K q hq_nn hq_sum) j v| ≤ δ := by
  rw [effDist_piecewiseStrat_eq M K p hp_nn hp_sum j hv,
      effDist_piecewiseStrat_eq M K q hq_nn hq_sum j hv]
  have hsub : (1 - ∑ k : Fin (K + 1), p k j * (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val)))) -
      (1 - ∑ k : Fin (K + 1), q k j * (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val)))) =
      ∑ k : Fin (K + 1), (q k j - p k j) * (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val))) := by
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsub]
  have hwnn : ∀ k : Fin (K + 1),
      0 ≤ M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val)) := fun k => by
    have hle := M.F_monotoneOn_Iic
      (max_le hv (binPt_le_one M K k.val (by omega)))
      (max_le hv (binPt_le_one M K (k.val + 1) (by omega)))
      (max_le_max_left v (binPt_mono M K (Nat.le_succ k.val)))
    linarith
  have hwsum : ∑ k : Fin (K + 1),
      (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val))) ≤ 1 := by
    have hteles : ∀ r : ℕ, r ≤ K + 1 →
        ∑ k ∈ Finset.range r, (M.F (max v (binPt M K (k + 1))) - M.F (max v (binPt M K k))) =
          M.F (max v (binPt M K r)) - M.F (max v (binPt M K 0)) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih (by omega)]; ring
    rw [Fin.sum_univ_eq_sum_range (fun k => M.F (max v (binPt M K (k + 1))) - M.F (max v (binPt M K k))) (K + 1),
        hteles (K + 1) le_rfl, binPt_top, binPt_zero, max_eq_right hv, M.hF_1]
    have hFnn := (M.F_mem_Icc_Iic (max_le hv M.ha1.le)).1
    linarith
  calc |∑ k : Fin (K + 1), (q k j - p k j) *
          (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val)))|
      ≤ ∑ k : Fin (K + 1), |(q k j - p k j) *
          (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (K + 1), |p k j - q k j| *
          (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_sub_comm, abs_of_nonneg (hwnn k)]
    _ ≤ ∑ k : Fin (K + 1), δ *
          (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val))) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hpq k j) (hwnn k)
    _ = δ * ∑ k : Fin (K + 1),
          (M.F (max v (binPt M K (k.val + 1))) - M.F (max v (binPt M K k.val))) := by
        rw [← Finset.mul_sum]
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hwsum hδ
    _ = δ := mul_one δ

private lemma continuousOn_sup'_finset {α ι : Type*} [TopologicalSpace α]
    {s : Set α} (t : Finset ι) (ht : t.Nonempty) (f : ι → α → ℝ)
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => t.sup' ht (fun i => f i x)) s := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s' ha hs' ih =>
    have heq : (fun x => (Finset.cons a s' ha).sup' (Finset.cons_nonempty ha) (fun i => f i x)) =
        (fun x => max (f a x) (s'.sup' hs' (fun i => f i x))) := by
      ext x; exact Finset.sup'_cons hs' _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s')).sup
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma intervalIntegrable_sum_finset {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ t, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun v => ∑ i ∈ t, f i v) volume a b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (t : Finset ι)
    (f : ι → α → ℝ) (L : ι → ℝ) (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, L i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Existence of a binwise Nash strategy `θ^(K)` with SR-gap integral at most `2(1 - a)/(K + 1)`. -/
private lemma exists_approx_sr_visit (M : Market) (mechs : Fin M.m → HierarchicalMech) (K : ℕ) :
    ∃ θ : VisitStrategy M,
      ∫ v in M.a..1,
        (Finset.univ.sup' Finset.univ_nonempty (fun j => surplus M (mechs j) (effDist M θ j) v) -
          ∑ j : Fin M.m, θ.θ j v * surplus M (mechs j) (effDist M θ j) v) * M.f v ≤
        2 * (1 - M.a) / ((K : ℝ) + 1) := by
  let d := M.m - 1
  have hm_eq : d + 1 = M.m := by have := M.hm; omega
  let em : Fin (d + 1) ≃ Fin M.m := finCongr hm_eq
  -- Transport `p ∈ prodSimplex (K + 1) d` to `VisitStrategy M`
  let stratOf : ∀ p : Fin (K + 1) → Fin (d + 1) → ℝ, VisitStrategy M := fun p =>
    if hp : p ∈ prodSimplex (K + 1) d then
      piecewiseStrat M K (fun k j => p k (em.symm j))
        (fun k j => (hp k).1 (em.symm j))
        (fun k => by rw [← Equiv.sum_comp em]; simpa using (hp k).2)
    else uniformVisit M
  -- Binwise average surplus payoff `u p k i`
  let u : (Fin (K + 1) → Fin (d + 1) → ℝ) → Fin (K + 1) → Fin (d + 1) → ℝ := fun p k i =>
    ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
      surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v
  -- Continuity of `u` on `prodSimplex (K + 1) d`
  have hu_cont : ContinuousOn u (prodSimplex (K + 1) d) := by
    refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun i => ?_
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hn1 : (0 : ℝ) < (M.n : ℝ) - 1 := M.n_sub_one_pos_real
    refine ⟨ε / ((M.n : ℝ) - 1), div_pos hε hn1, fun q hq hdist => ?_⟩
    rw [Real.dist_eq]
    have hδ : 0 ≤ dist q p := dist_nonneg
    have hcoord_diff : ∀ k' j, |q k' (em.symm j) - p k' (em.symm j)| ≤ dist q p := fun k' j => by
      have h1 : dist (q k') (p k') ≤ dist q p := dist_le_pi_dist q p k'
      have h2 : dist (q k' (em.symm j)) (p k' (em.symm j)) ≤ dist (q k') (p k') :=
        dist_le_pi_dist (q k') (p k') (em.symm j)
      rw [Real.dist_eq] at h2
      exact h2.trans h1
    have hF_diff : ∀ v ≤ 1, |effDist M (stratOf q) (em i) v - effDist M (stratOf p) (em i) v| ≤ dist q p := by
      intro v hv
      simp only [stratOf, hq, hp, ↓reduceDIte]
      exact abs_effDist_piecewiseStrat_sub_le M K _ _ _ _ _ _ hδ hcoord_diff (em i) hv
    have hs_diff : ∀ v ∈ Icc (binPt M K k.val) (binPt M K (k.val + 1)),
        |surplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v -
          surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v| ≤ ((M.n : ℝ) - 1) * dist q p := by
      intro v hv
      have hv0 : 0 ≤ v := M.ha0.trans ((binPt_ge_a M K k.val).trans hv.1)
      have hv1 : v ≤ 1 := hv.2.trans (binPt_le_one M K (k.val + 1) (by omega))
      exact abs_surplus_sub_surplus_le M (mechs (em i)) hδ
        (vs_effDist_monotoneOn (stratOf q) (em i))
        (vs_effDist_monotoneOn (stratOf p) (em i))
        (fun x hx => ⟨effDist_nonneg _ _ hx, effDist_le_one _ _ hx⟩)
        (fun x hx => ⟨effDist_nonneg _ _ hx, effDist_le_one _ _ hx⟩)
        hF_diff hv0 hv1
    have hle_bin : binPt M K k.val ≤ binPt M K (k.val + 1) := binPt_mono M K (Nat.le_succ _)
    have hsub_a1 : Icc (binPt M K k.val) (binPt M K (k.val + 1)) ⊆ Icc M.a 1 :=
      Icc_subset_Icc (binPt_ge_a M K k.val) (binPt_le_one M K (k.val + 1) (by omega))
    have hint_q : IntervalIntegrable
        (fun v => surplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v)
        volume (binPt M K k.val) (binPt M K (k.val + 1)) := by
      have hsc := surplus_continuousOn M (mechs (em i)) (effDist M (stratOf q) (em i))
        (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx)
      exact ((hsc.mono (hsub_a1.trans Icc_subset_Iic_self)).mul (M.hf_cont.mono hsub_a1)).intervalIntegrable_of_Icc hle_bin
    have hint_p : IntervalIntegrable
        (fun v => surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v)
        volume (binPt M K k.val) (binPt M K (k.val + 1)) := by
      have hsc := surplus_continuousOn M (mechs (em i)) (effDist M (stratOf p) (em i))
        (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx)
      exact ((hsc.mono (hsub_a1.trans Icc_subset_Iic_self)).mul (M.hf_cont.mono hsub_a1)).intervalIntegrable_of_Icc hle_bin
    dsimp only [u]
    rw [← intervalIntegral.integral_sub hint_q hint_p]
    have hbd : |∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
        (surplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
          surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v)| ≤
        ((M.n : ℝ) - 1) * dist q p := by
      calc |∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
              (surplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
                surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v)|
          ≤ ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
              |surplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
                surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v| :=
            intervalIntegral.abs_integral_le_integral_abs hle_bin
        _ ≤ ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
              (((M.n : ℝ) - 1) * dist q p) * M.f v := by
            apply intervalIntegral.integral_mono_on hle_bin (hint_q.sub hint_p).abs
              ((M.f_intervalIntegrable (binPt_le_one M K k.val (by omega))
                (binPt_le_one M K (k.val + 1) (by omega))).const_mul _)
            intro v hv
            have hfac : surplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
                surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v =
                (surplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v -
                  surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v) * M.f v := by ring
            rw [hfac, abs_mul, abs_of_nonneg (M.f_nonneg_Iic (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega))))]
            exact mul_le_mul_of_nonneg_right (hs_diff v hv)
              (M.f_nonneg_Iic (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega))))
        _ = (((M.n : ℝ) - 1) * dist q p) * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
            rw [intervalIntegral.integral_const_mul,
                M.integral_f (binPt_le_one M K k.val (by omega)) (binPt_le_one M K (k.val + 1) (by omega))]
        _ ≤ (((M.n : ℝ) - 1) * dist q p) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn1.le hδ)
            have h1 := M.F_mem_Icc_Iic (binPt_le_one M K (k.val + 1) (by omega))
            have h2 := M.F_mem_Icc_Iic (binPt_le_one M K k.val (by omega))
            linarith [h1.2, h2.1]
        _ = ((M.n : ℝ) - 1) * dist q p := mul_one _
    calc |∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
            (surplus M (mechs (em i)) (effDist M (stratOf q) (em i)) v * M.f v -
              surplus M (mechs (em i)) (effDist M (stratOf p) (em i)) v * M.f v)|
        ≤ ((M.n : ℝ) - 1) * dist q p := hbd
      _ < ((M.n : ℝ) - 1) * (ε / ((M.n : ℝ) - 1)) := mul_lt_mul_of_pos_left hdist hn1
      _ = ε := mul_div_cancel₀ ε hn1.ne'
  -- Apply `nash_prod_stdSimplex`!
  obtain ⟨p, hp_mem, hp_nash⟩ := nash_prod_stdSimplex (K + 1) d u hu_cont
  let θ := stratOf p
  have hθ_eq : θ = piecewiseStrat M K (fun k j => p k (em.symm j))
      (fun k j => (hp_mem k).1 (em.symm j))
      (fun k => by rw [← Equiv.sum_comp em]; simpa using (hp_mem k).2) := by
    simp [θ, stratOf, hp_mem]
  refine ⟨θ, ?_⟩
  let s : Fin M.m → ℝ → ℝ := fun j v => surplus M (mechs j) (effDist M θ j) v
  let S : ℝ → ℝ := fun v => Finset.univ.sup' Finset.univ_nonempty (fun j => s j v)
  have hs_cont : ∀ j, ContinuousOn (s j) (Icc M.a 1) := fun j =>
    (surplus_continuousOn M (mechs j) (effDist M θ j) (vs_effDist_monotoneOn θ j)
      (fun x hx => effDist_nonneg θ j hx) (fun x hx => effDist_le_one θ j hx)).mono Icc_subset_Iic_self
  have hS_cont : ContinuousOn S (Icc M.a 1) :=
    continuousOn_sup'_finset Finset.univ Finset.univ_nonempty s (fun j _ => hs_cont j)
  have hS_int : IntervalIntegrable (fun v => S v * M.f v) volume M.a 1 :=
    (hS_cont.mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
  have hθs_int : ∀ j, IntervalIntegrable (fun v => θ.θ j v * s j v * M.f v) volume M.a 1 := by
    intro j
    have hmul : (fun v => θ.θ j v * s j v * M.f v) = (fun v => (θ.θ j v * M.f v) * s j v) := by
      ext v; ring
    rw [hmul]
    exact (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).mul_continuousOn
      (by rw [uIcc_of_le M.ha1.le]; exact hs_cont j)
  have hgap_int : IntervalIntegrable (fun v => (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v)
      volume M.a 1 := by
    have hrew : (fun v => (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v) =
        (fun v => S v * M.f v - ∑ j : Fin M.m, θ.θ j v * s j v * M.f v) := by
      ext v; rw [sub_mul, Finset.sum_mul]
    rw [hrew]
    exact hS_int.sub (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_int j)
  -- Split integral across the `K + 1` bins
  rw [integral_split_bins M K hgap_int]
  let h : ℝ := (1 - M.a) / ((K : ℝ) + 1)
  have hh_pos : 0 < h := div_pos (by linarith [M.ha1]) (by positivity)
  have hbin_bound : ∀ k : Fin (K + 1),
      ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
        (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v ≤
      2 * h * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
    intro k
    have hle_bin : binPt M K k.val ≤ binPt M K (k.val + 1) := binPt_mono M K (Nat.le_succ _)
    have hsub_a1 : uIcc (binPt M K k.val) (binPt M K (k.val + 1)) ⊆ uIcc M.a 1 := by
      rw [uIcc_of_le hle_bin, uIcc_of_le M.ha1.le]
      exact Icc_subset_Icc (binPt_ge_a M K k.val) (binPt_le_one M K (k.val + 1) (by omega))
    -- Pick a seller `j_k` maximizing `s j (binPt M K k.val)`
    obtain ⟨jk, _, hjk_max⟩ :=
      Finset.exists_max_image Finset.univ (fun j => s j (binPt M K k.val)) Finset.univ_nonempty
    have hptwise : ∀ v ∈ Icc (binPt M K k.val) (binPt M K (k.val + 1)),
        S v ≤ s jk v + 2 * h := by
      intro v hv
      have hwidth : |v - binPt M K k.val| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
        have hdiff : binPt M K (k.val + 1) - binPt M K k.val = h := by
          unfold binPt; push_cast; ring
        linarith [hv.2]
      have hS_le : S v ≤ s jk (binPt M K k.val) + h := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        have hlip := abs_surplus_sub_le M (mechs j) (vs_effDist_monotoneOn θ j)
          (fun x hx => ⟨effDist_nonneg θ j hx, effDist_le_one θ j hx⟩)
          (binPt_le_one M K k.val (by omega)) (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega)))
        have h1 : s j v - s j (binPt M K k.val) ≤ h := (le_abs_self _).trans (hlip.trans hwidth)
        have h2 := hjk_max j (Finset.mem_univ j)
        linarith
      have hjk_lip := abs_surplus_sub_le M (mechs jk) (vs_effDist_monotoneOn θ jk)
        (fun x hx => ⟨effDist_nonneg θ jk hx, effDist_le_one θ jk hx⟩)
        (binPt_le_one M K k.val (by omega)) (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega)))
      have h3 : s jk (binPt M K k.val) - s jk v ≤ h := by
        have := neg_le_abs (s jk v - s jk (binPt M K k.val))
        linarith
      linarith
    -- Rewrite the integral on bin `k` as `∫ S * f - ∑ j, p k j * ∫ s_j * f`
    have hS_k_int := hS_int.mono_set hsub_a1
    have hθs_k_int : ∀ j, IntervalIntegrable (fun v => θ.θ j v * s j v * M.f v) volume
        (binPt M K k.val) (binPt M K (k.val + 1)) := fun j => (hθs_int j).mono_set hsub_a1
    have hrew_bin : ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
        (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v =
        (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), S v * M.f v) -
        ∑ j : Fin M.m, p k (em.symm j) *
          ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s j v * M.f v := by
      have hfun : (fun v => (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v) =
          (fun v => S v * M.f v - ∑ j : Fin M.m, θ.θ j v * s j v * M.f v) := by
        ext v; rw [sub_mul, Finset.sum_mul]
      rw [hfun, intervalIntegral.integral_sub hS_k_int
            (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_k_int j),
          intervalIntegral.integral_finsetSum (fun j _ => hθs_k_int j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ t ∂volume, t ≠ binPt M K (k.val + 1) := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le hle_bin] at hmem
      have ht_oo : t ∈ Ioo (binPt M K k.val) (binPt M K (k.val + 1)) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
      have hθt : θ.θ j t = p k (em.symm j) := by
        rw [hθ_eq]
        exact piecewiseStrat_eq_on_bin M K _ _ _ k j ht_oo
      rw [hθt]; ring
    rw [hrew_bin]
    have hS_upper : ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), S v * M.f v ≤
        (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s jk v * M.f v) +
        2 * h * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
      have hsjk_int : IntervalIntegrable (fun v => s jk v * M.f v) volume
          (binPt M K k.val) (binPt M K (k.val + 1)) :=
        ((hs_cont jk).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le |>.mono_set hsub_a1
      have h2hf_int : IntervalIntegrable (fun v => 2 * h * M.f v) volume
          (binPt M K k.val) (binPt M K (k.val + 1)) :=
        (M.f_intervalIntegrable (binPt_le_one M K k.val (by omega))
          (binPt_le_one M K (k.val + 1) (by omega))).const_mul _
      calc ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), S v * M.f v
          ≤ ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), (s jk v * M.f v + 2 * h * M.f v) := by
            apply intervalIntegral.integral_mono_on hle_bin hS_k_int (hsjk_int.add h2hf_int)
            intro v hv
            have hfnn := M.f_nonneg_Iic (hv.2.trans (binPt_le_one M K (k.val + 1) (by omega)))
            have := mul_le_mul_of_nonneg_right (hptwise v hv) hfnn
            linarith
        _ = (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s jk v * M.f v) +
            2 * h * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
            rw [intervalIntegral.integral_add hsjk_int h2hf_int, intervalIntegral.integral_const_mul,
                M.integral_f (binPt_le_one M K k.val (by omega)) (binPt_le_one M K (k.val + 1) (by omega))]
    -- Nash condition in bin `k`: `∫ s jk * f ≤ ∑ j, p k (em.symm j) * ∫ s j * f`
    have hnash_k : ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s jk v * M.f v ≤
        ∑ j : Fin M.m, p k (em.symm j) *
          ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s j v * M.f v := by
      have h1 := hp_nash k (em.symm jk)
      dsimp only [u] at h1
      rw [Equiv.apply_symm_apply] at h1
      have hsum_eq : ∑ l : Fin (d + 1), p k l *
          (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s (em l) v * M.f v) =
          ∑ j : Fin M.m, p k (em.symm j) *
          (∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)), s j v * M.f v) := by
        rw [← Equiv.sum_comp em]
        refine Finset.sum_congr rfl fun l _ => by simp
      linarith
    linarith
  -- Sum over all `k : Fin (K + 1)`
  calc ∑ k : Fin (K + 1),
        ∫ v in (binPt M K k.val)..(binPt M K (k.val + 1)),
          (S v - ∑ j : Fin M.m, θ.θ j v * s j v) * M.f v
      ≤ ∑ k : Fin (K + 1), 2 * h * (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) :=
        Finset.sum_le_sum fun k _ => hbin_bound k
    _ = 2 * h * ∑ k : Fin (K + 1), (M.F (binPt M K (k.val + 1)) - M.F (binPt M K k.val)) := by
        rw [← Finset.mul_sum]
    _ = 2 * h * (M.F 1 - M.F M.a) := by
        congr 1
        have hteles : ∀ r : ℕ,
            ∑ k ∈ Finset.range r, (M.F (binPt M K (k + 1)) - M.F (binPt M K k)) =
              M.F (binPt M K r) - M.F (binPt M K 0) := by
          intro r; induction r with
          | zero => simp
          | succ r ih => rw [Finset.sum_range_succ, ih]; ring
        rw [Fin.sum_univ_eq_sum_range (fun k => M.F (binPt M K (k + 1)) - M.F (binPt M K k)) (K + 1),
            hteles (K + 1), binPt_top, binPt_zero]
    _ = 2 * (1 - M.a) / ((K : ℝ) + 1) := by
        rw [M.hF_1, M.hF_a]; dsimp only [h]; ring

/-- Continuous extension of `M.f` to all of `ℝ` (constant outside `[M.a, 1]`),
guaranteeing global Borel measurability. -/
private noncomputable def fExt (M : Market) (v : ℝ) : ℝ :=
  M.f (max M.a (min 1 v))

private lemma fExt_continuous (M : Market) : Continuous (fExt M) := by
  have hclamp : Continuous (fun v : ℝ => max M.a (min 1 v)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmaps : ∀ v : ℝ, max M.a (min 1 v) ∈ Icc M.a 1 := fun v =>
    ⟨le_max_left _ _, max_le M.ha1.le (min_le_left _ _)⟩
  exact M.hf_cont.comp_continuous hclamp hmaps

private lemma fExt_eq_on_Icc (M : Market) {v : ℝ} (hv : v ∈ Icc M.a 1) :
    fExt M v = M.f v := by
  unfold fExt
  rw [min_eq_right hv.2, max_eq_right hv.1]

/-- Recover a `VisitStrategy M` from any feasible cumulative effective-distribution profile `G`. -/
private lemma exists_visitStrategy_of_effDist_limit (M : Market) (G : Fin M.m → ℝ → ℝ)
    (hG_one : ∀ j, G j 1 = 1)
    (hG_diff : ∀ j, ∀ {u v : ℝ}, u ≤ v → v ≤ 1 →
      0 ≤ G j v - G j u ∧ G j v - G j u ≤ M.F v - M.F u)
    (hG_sum : ∀ v ≤ 1, ∑ j : Fin M.m, (1 - G j v) = 1 - M.F v)
    (hG_const_below : ∀ j, ∀ v ≤ M.a, G j v = G j M.a) :
    ∃ θstar : VisitStrategy M, ∀ j : Fin M.m, ∀ v ≤ 1, effDist M θstar j v = G j v := by
  obtain ⟨B, hBpos, hB⟩ := M.f_bddAbove
  have hG_lip : ∀ j, LipschitzOnWith ⟨B, hBpos.le⟩ (G j) (Iic 1) := by
    intro j
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · have h1 := hG_diff j hxy hy
      have h2 : M.F y - M.F x ≤ B * (y - x) := by
        rw [← M.integral_f hx hy]
        calc ∫ t in x..y, M.f t
            ≤ ∫ _ in x..y, B := intervalIntegral.integral_mono_on hxy
              (M.f_intervalIntegrable hx hy) intervalIntegrable_const
              (fun t ht => hB t (ht.2.trans hy))
          _ = B * (y - x) := by simp [mul_comm]
      rw [abs_sub_comm, abs_of_nonneg h1.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      change G j y - G j x ≤ B * (y - x)
      linarith [h1.2]
    · have h1 := hG_diff j hyx hx
      have h2 : M.F x - M.F y ≤ B * (x - y) := by
        rw [← M.integral_f hy hx]
        calc ∫ t in y..x, M.f t
            ≤ ∫ _ in y..x, B := intervalIntegral.integral_mono_on hyx
              (M.f_intervalIntegrable hy hx) intervalIntegrable_const
              (fun t ht => hB t (ht.2.trans hx))
          _ = B * (x - y) := by simp [mul_comm]
      rw [abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.mpr hyx)]
      change G j x - G j y ≤ B * (x - y)
      linarith [h1.2]
  have hG_ac : ∀ j, AbsolutelyContinuousOnInterval (G j) M.a 1 := fun j =>
    ((hG_lip j).mono (by rw [uIcc_of_le M.ha1.le]; exact Icc_subset_Iic_self)).absolutelyContinuousOnInterval
  let GoodSet : Set ℝ :=
    { v ∈ Ioo M.a 1 | (∀ j : Fin M.m, 0 ≤ deriv (G j) v) ∧ ∑ j : Fin M.m, deriv (G j) v = fExt M v }
  have hGood_meas : MeasurableSet GoodSet := by
    have h1 : MeasurableSet (Ioo M.a 1) := measurableSet_Ioo
    have h2 : MeasurableSet { v : ℝ | ∀ j : Fin M.m, 0 ≤ deriv (G j) v } := by
      have : { v : ℝ | ∀ j : Fin M.m, 0 ≤ deriv (G j) v } =
          ⋂ j : Fin M.m, { v : ℝ | 0 ≤ deriv (G j) v } := by ext v; simp
      rw [this]
      exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_deriv _)
    have h3 : MeasurableSet { v : ℝ | ∑ j : Fin M.m, deriv (G j) v = fExt M v } :=
      measurableSet_eq_fun (Finset.measurable_sum _ fun j _ => measurable_deriv _)
        (fExt_continuous M).measurable
    exact h1.inter (h2.inter h3)
  have hGood_ae : ∀ᵐ v ∂volume, v ∈ Ioo M.a 1 → v ∈ GoodSet := by
    have hall_diff : ∀ᵐ v ∂volume, ∀ j : Fin M.m, v ∈ uIcc M.a 1 → DifferentiableAt ℝ (G j) v :=
      ae_all_iff.mpr fun j => (hG_ac j).ae_differentiableAt
    filter_upwards [hall_diff] with v hv hv_oo
    have hv_uIcc : v ∈ uIcc M.a 1 := by
      rw [uIcc_of_le M.ha1.le]; exact Ioo_subset_Icc_self hv_oo
    have hdiff_j : ∀ j, HasDerivAt (G j) (deriv (G j) v) v := fun j =>
      (hv j hv_uIcc).hasDerivAt
    have hnn_j : ∀ j, 0 ≤ deriv (G j) v := by
      intro j
      have hslope := hasDerivAt_iff_tendsto_slope.mp (hdiff_j j)
      have hright := hslope.mono_left (nhdsGT_le_nhdsNE v)
      have hev : ∀ᶠ y in 𝓝[>] v, 0 ≤ slope (G j) v y := by
        have hnhds : Ioo v 1 ∈ 𝓝[>] v := Ioo_mem_nhdsGT hv_oo.2
        filter_upwards [hnhds] with y hy
        rw [slope_def_field]
        exact div_nonneg (hG_diff j hy.1.le hy.2.le).1 (sub_pos.mpr hy.1).le
      exact ge_of_tendsto hright hev
    have hsum_deriv : ∑ j : Fin M.m, deriv (G j) v = fExt M v := by
      rw [fExt_eq_on_Icc M (Ioo_subset_Icc_self hv_oo)]
      have hsum_hasDeriv : HasDerivAt (fun x => ∑ j : Fin M.m, G j x)
          (∑ j : Fin M.m, deriv (G j) v) v :=
        HasDerivAt.fun_sum fun j _ => hdiff_j j
      have hF_hasDeriv : HasDerivAt (fun x => (M.m : ℝ) - 1 + M.F x) (M.f v) v :=
        (M.hF_deriv_open v hv_oo).const_add ((M.m : ℝ) - 1)
      have hev : (fun x => ∑ j : Fin M.m, G j x) =ᶠ[𝓝 v] (fun x => (M.m : ℝ) - 1 + M.F x) := by
        filter_upwards [isOpen_Ioo.mem_nhds hv_oo] with x hx
        have hs := hG_sum x hx.2.le
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hs
        linarith
      exact (hsum_hasDeriv.congr_of_eventuallyEq hev.symm).unique hF_hasDeriv
    exact ⟨hv_oo, hnn_j, hsum_deriv⟩
  let θstar : VisitStrategy M :=
    { θ := fun j v => if v ∈ GoodSet then deriv (G j) v / fExt M v else 1 / (M.m : ℝ)
      hmeas := fun j =>
        Measurable.ite hGood_meas ((measurable_deriv _).div (fExt_continuous M).measurable)
          measurable_const
      hnonneg := fun j v => by
        split_ifs with hv
        · exact div_nonneg (hv.2.1 j)
            (by rw [fExt_eq_on_Icc M (Ioo_subset_Icc_self hv.1)]
                exact (M.hf_pos v (Ioo_subset_Icc_self hv.1)).le)
        · exact div_nonneg zero_le_one M.m_pos_real.le
      hsum := fun v _ => by
        split_ifs with hv
        · rw [← Finset.sum_div, hv.2.2]
          have hfpos : 0 < fExt M v := by
            rw [fExt_eq_on_Icc M (Ioo_subset_Icc_self hv.1)]
            exact M.hf_pos v (Ioo_subset_Icc_self hv.1)
          exact div_self hfpos.ne'
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_one_div_cancel M.m_pos_real.ne' }
  refine ⟨θstar, fun j v hv => ?_⟩
  suffices hIcc : ∀ u ∈ Icc M.a 1, effDist M θstar j u = G j u by
    by_cases hva : v ≤ M.a
    · rw [effDist_const_below_a θstar j hva, hG_const_below j v hva]
      exact hIcc M.a (left_mem_Icc.mpr M.ha1.le)
    · exact hIcc v ⟨le_of_not_ge hva, hv⟩
  intro u hu
  unfold effDist
  have hcongr : ∫ t in u..1, θstar.θ j t * M.f t = ∫ t in u..1, deriv (G j) t := by
    apply intervalIntegral.integral_congr_ae
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
    filter_upwards [hGood_ae, hne1] with t ht ht1 hmem
    rw [uIoc_of_le hu.2] at hmem
    have ht_oo : t ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt hu.1 hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    have ht_good : t ∈ GoodSet := ht ht_oo
    have hfpos : 0 < M.f t := M.hf_pos t (Ioo_subset_Icc_self ht_oo)
    simp only [θstar, ht_good, ↓reduceIte, fExt_eq_on_Icc M (Ioo_subset_Icc_self ht_oo)]
    exact div_mul_cancel₀ _ hfpos.ne'
  rw [hcongr]
  have hsub_uIcc : uIcc u 1 ⊆ uIcc M.a 1 := by
    rw [uIcc_of_le hu.2, uIcc_of_le M.ha1.le]; exact Icc_subset_Icc_left hu.1
  rw [((hG_ac j).mono hsub_uIcc).integral_deriv_eq_sub, hG_one j]
  ring

/-- Arzelà–Ascoli subsequence extraction for any sequence of visit strategies `θSeq : ℕ → VisitStrategy M`. -/
private lemma exists_unif_limit_visitStrategy (M : Market) (θSeq : ℕ → VisitStrategy M) :
    ∃ (θstar : VisitStrategy M) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ ε > 0, ∃ R : ℕ, ∀ r ≥ R, ∀ j : Fin M.m, ∀ v ≤ 1,
        |effDist M (θSeq (φ r)) j v - effDist M θstar j v| ≤ ε := by
  obtain ⟨B, hBpos, hB⟩ := M.f_bddAbove
  let F_bcf : ℕ → BoundedContinuousFunction (Icc M.a 1) (Fin M.m → ℝ) := fun K =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun v j => effDist M (θSeq K) j v.1,
        continuous_pi fun j =>
          ((effDist_continuousOn (θSeq K) j).mono Icc_subset_Iic_self).comp_continuous
            continuous_subtype_val (fun v => v.2)⟩
      1
      (fun x y => by
        rw [dist_pi_le_iff zero_le_one]
        intro j
        rw [Real.dist_eq]
        have hx := vs_effDist_mem_Icc (θSeq K) j x.2.2
        have hy := vs_effDist_mem_Icc (θSeq K) j y.2.2
        have hx0 := effDist_nonneg (θSeq K) j x.2.2
        have hy0 := effDist_nonneg (θSeq K) j y.2.2
        change |effDist M (θSeq K) j x.1 - effDist M (θSeq K) j y.1| ≤ 1
        rw [abs_le]; constructor <;> linarith [hx.2, hy.2, hx0, hy0])
  have : CompactSpace (Icc M.a 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let box : Set (Fin M.m → ℝ) := Set.pi Set.univ (fun _ : Fin M.m => Icc (0 : ℝ) 1)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hin_box : ∀ g ∈ Set.range F_bcf, ∀ x : Icc M.a 1, g x ∈ box := by
    rintro _ ⟨K, rfl⟩ x j _
    exact ⟨effDist_nonneg (θSeq K) j x.2.2, effDist_le_one (θSeq K) j x.2.2⟩
  have hequi : Equicontinuous ((↑) : (Set.range F_bcf) → Icc M.a 1 → (Fin M.m → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε / B, div_pos hε hBpos, fun y hy ⟨_, K, rfl⟩ => ?_⟩
    have hlip : dist (F_bcf K x) (F_bcf K y) ≤ B * dist x y := by
      rw [dist_pi_le_iff (mul_nonneg hBpos.le dist_nonneg)]
      intro j
      exact (effDist_lipschitzOn M (θSeq K) j hBpos.le hB).dist_le_mul x.1 x.2.2 y.1 y.2.2
    calc dist (F_bcf K x) (F_bcf K y)
        ≤ B * dist x y := hlip
      _ = B * dist y x := by rw [dist_comm]
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hy hBpos
      _ = ε := mul_div_cancel₀ ε hBpos.ne'
  have hcompact : IsCompact (closure (Set.range F_bcf)) :=
    BoundedContinuousFunction.arzela_ascoli box hbox_compact (Set.range F_bcf)
      (fun g x hg => hin_box g hg x) hequi
  obtain ⟨F_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    hcompact.tendsto_subseq (fun K => subset_closure (Set.mem_range_self K))
  let G : Fin M.m → ℝ → ℝ := fun j v =>
    if hv : v ≤ M.a then F_lim ⟨M.a, left_mem_Icc.mpr M.ha1.le⟩ j
    else if hv1 : v ≤ 1 then F_lim ⟨v, ⟨le_of_not_ge hv, hv1⟩⟩ j
    else 1
  have hG_unif : ∀ ε > 0, ∃ R : ℕ, ∀ r ≥ R, ∀ j : Fin M.m, ∀ v ≤ 1,
      |effDist M (θSeq (φ r)) j v - G j v| ≤ ε := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_lim
    obtain ⟨R, hR⟩ := hφ_lim ε hε
    refine ⟨R, fun r hr j v hv => ?_⟩
    have hdist_r : dist (F_bcf (φ r)) F_lim < ε := hR r hr
    by_cases hva : v ≤ M.a
    · rw [effDist_const_below_a (θSeq (φ r)) j hva]
      simp only [G, hva, ↓reduceDIte]
      have h1 : dist (F_bcf (φ r) ⟨M.a, left_mem_Icc.mpr M.ha1.le⟩)
          (F_lim ⟨M.a, left_mem_Icc.mpr M.ha1.le⟩) ≤ dist (F_bcf (φ r)) F_lim :=
        BoundedContinuousFunction.dist_coe_le_dist _
      have h2 := (dist_le_pi_dist _ _ j).trans h1
      rw [Real.dist_eq] at h2
      exact h2.trans hdist_r.le
    · simp only [G, hva, hv, ↓reduceDIte]
      have h1 : dist (F_bcf (φ r) ⟨v, ⟨le_of_not_ge hva, hv⟩⟩)
          (F_lim ⟨v, ⟨le_of_not_ge hva, hv⟩⟩) ≤ dist (F_bcf (φ r)) F_lim :=
        BoundedContinuousFunction.dist_coe_le_dist _
      have h2 := (dist_le_pi_dist _ _ j).trans h1
      rw [Real.dist_eq] at h2
      exact h2.trans hdist_r.le
  have hG_tendsto : ∀ j : Fin M.m, ∀ v ≤ 1,
      Tendsto (fun r => effDist M (θSeq (φ r)) j v) atTop (𝓝 (G j v)) := by
    intro j v hv
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hG_unif (ε / 2) (half_pos hε)
    exact ⟨R, fun r hr => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hR r hr j v hv) (half_lt_self hε)⟩
  have hG_one : ∀ j, G j 1 = 1 := fun j =>
    tendsto_nhds_unique (hG_tendsto j 1 le_rfl)
      (by simp_rw [vs_effDist_one]; exact tendsto_const_nhds)
  have hG_diff : ∀ j, ∀ {u v : ℝ}, u ≤ v → v ≤ 1 →
      0 ≤ G j v - G j u ∧ G j v - G j u ≤ M.F v - M.F u := fun j u v huv hv =>
    ⟨ge_of_tendsto' ((hG_tendsto j v hv).sub (hG_tendsto j u (huv.trans hv)))
       (fun r => (effDist_le_F_diff (θSeq (φ r)) j huv hv).1),
     le_of_tendsto' ((hG_tendsto j v hv).sub (hG_tendsto j u (huv.trans hv)))
       (fun r => (effDist_le_F_diff (θSeq (φ r)) j huv hv).2)⟩
  have hG_sum : ∀ v ≤ 1, ∑ j : Fin M.m, (1 - G j v) = 1 - M.F v := by
    intro v hv
    have hlim : Tendsto (fun r => ∑ j : Fin M.m, (1 - effDist M (θSeq (φ r)) j v))
        atTop (𝓝 (∑ j : Fin M.m, (1 - G j v))) :=
      tendsto_sum_finset Finset.univ _ _ fun j _ => tendsto_const_nhds.sub (hG_tendsto j v hv)
    have hconst : ∀ r, ∑ j : Fin M.m, (1 - effDist M (θSeq (φ r)) j v) = 1 - M.F v :=
      fun r => effDist_sum_one_sub (θSeq (φ r)) hv
    simp_rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hG_const_below : ∀ j, ∀ v ≤ M.a, G j v = G j M.a := fun j v hv => by simp [G, hv]
  obtain ⟨θstar, heff_star⟩ :=
    exists_visitStrategy_of_effDist_limit M G hG_one hG_diff hG_sum hG_const_below
  refine ⟨θstar, φ, hφ_mono, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hG_unif ε hε
  exact ⟨R, fun r hr j v hv => by rw [heff_star j v hv]; exact hR r hr j v hv⟩

/-- **Proposition 2 (General SR Existence)**: For ANY market `M` and ANY profile of
hierarchical mechanisms `mechs : Fin M.m → HierarchicalMech`, there exists a sequentially
rational visit strategy `θ : VisitStrategy M`. -/
theorem prop2_sr_exists (M : Market) (mechs : Fin M.m → HierarchicalMech) :
    ∃ θ : VisitStrategy M, IsSR M mechs θ := by
  choose θSeq hθSeq using fun K => exists_approx_sr_visit M mechs K
  obtain ⟨θstar, φ, hφ_mono, hF_unif⟩ := exists_unif_limit_visitStrategy M θSeq
  refine ⟨θstar, ?_⟩
  let sStar : Fin M.m → ℝ → ℝ := fun j v => surplus M (mechs j) (effDist M θstar j) v
  let SStar : ℝ → ℝ := fun v => Finset.univ.sup' Finset.univ_nonempty (fun j => sStar j v)
  let sSeq : ℕ → Fin M.m → ℝ → ℝ := fun r j v => surplus M (mechs j) (effDist M (θSeq (φ r)) j) v
  let SSeq : ℕ → ℝ → ℝ := fun r v => Finset.univ.sup' Finset.univ_nonempty (fun j => sSeq r j v)
  have hG_Icc : ∀ j, ∀ v ≤ 1, effDist M θstar j v ∈ Icc (0 : ℝ) 1 := fun j v hv =>
    ⟨effDist_nonneg θstar j hv, effDist_le_one θstar j hv⟩
  have hF_tendsto : ∀ j : Fin M.m, ∀ v ≤ 1,
      Tendsto (fun r => effDist M (θSeq (φ r)) j v) atTop (𝓝 (effDist M θstar j v)) := by
    intro j v hv
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R, hR⟩ := hF_unif (ε / 2) (half_pos hε)
    exact ⟨R, fun r hr => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hR r hr j v hv) (half_lt_self hε)⟩
  have halloc_unif : ∀ ε > 0, ∃ R : ℕ, ∀ r ≥ R, ∀ j : Fin M.m, ∀ v ≤ 1,
      |alloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
        alloc M (mechs j) (effDist M θstar j) v| ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hF_unif (ε / ((M.n : ℝ) - 1)) (div_pos hε M.n_sub_one_pos_real)
    refine ⟨R, fun r hr j v hv => ?_⟩
    calc |alloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
            alloc M (mechs j) (effDist M θstar j) v|
        ≤ ((M.n : ℝ) - 1) * (ε / ((M.n : ℝ) - 1)) :=
          abs_alloc_sub_alloc_le M (mechs j) (div_pos hε M.n_sub_one_pos_real).le
            (fun x hx => ⟨effDist_nonneg _ _ hx, effDist_le_one _ _ hx⟩)
            (hG_Icc j) (fun x hx => hR r hr j x hx) hv
      _ = ε := mul_div_cancel₀ ε M.n_sub_one_pos_real.ne'
  have hsurplus_unif : ∀ ε > 0, ∃ R : ℕ, ∀ r ≥ R, ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      |sSeq r j v - sStar j v| ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hF_unif (ε / ((M.n : ℝ) - 1)) (div_pos hε M.n_sub_one_pos_real)
    refine ⟨R, fun r hr j v hv => ?_⟩
    calc |sSeq r j v - sStar j v|
        ≤ ((M.n : ℝ) - 1) * (ε / ((M.n : ℝ) - 1)) :=
          abs_surplus_sub_surplus_le M (mechs j) (div_pos hε M.n_sub_one_pos_real).le
            (vs_effDist_monotoneOn _ _) (vs_effDist_monotoneOn _ _)
            (fun x hx => ⟨effDist_nonneg _ _ hx, effDist_le_one _ _ hx⟩)
            (hG_Icc j) (fun x hx => hR r hr j x hx) hv.1 hv.2
      _ = ε := mul_div_cancel₀ ε M.n_sub_one_pos_real.ne'
  have hsup_diff : ∀ {a b : Fin M.m → ℝ} {ε : ℝ}, (∀ j, |a j - b j| ≤ ε) →
      |Finset.univ.sup' Finset.univ_nonempty a - Finset.univ.sup' Finset.univ_nonempty b| ≤ ε := by
    intro a b ε hab
    rw [abs_le]
    constructor
    · have hle : Finset.univ.sup' Finset.univ_nonempty b ≤ Finset.univ.sup' Finset.univ_nonempty a + ε := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        have h1 : b j - a j ≤ ε := by
          have := hab j; rw [abs_sub_comm] at this; exact (le_abs_self _).trans this
        have h2 : a j ≤ Finset.univ.sup' Finset.univ_nonempty a := Finset.le_sup' a (Finset.mem_univ j)
        linarith
      linarith
    · have hle : Finset.univ.sup' Finset.univ_nonempty a ≤ Finset.univ.sup' Finset.univ_nonempty b + ε := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        have h1 : a j - b j ≤ ε := (le_abs_self _).trans (hab j)
        have h2 : b j ≤ Finset.univ.sup' Finset.univ_nonempty b := Finset.le_sup' b (Finset.mem_univ j)
        linarith
      linarith
  have hcont_S : ∀ θ : VisitStrategy M,
      ContinuousOn (fun v => Finset.univ.sup' Finset.univ_nonempty
        (fun j => surplus M (mechs j) (effDist M θ j) v)) (Icc M.a 1) := fun θ =>
    continuousOn_sup'_finset Finset.univ Finset.univ_nonempty
      (fun j v => surplus M (mechs j) (effDist M θ j) v)
      (fun j _ => (surplus_continuousOn M (mechs j) (effDist M θ j) (vs_effDist_monotoneOn θ j)
        (fun x hx => effDist_nonneg θ j hx) (fun x hx => effDist_le_one θ j hx)).mono Icc_subset_Iic_self)
  have hS_lim : Tendsto (fun r => ∫ v in M.a..1, SSeq r v * M.f v) atTop
      (𝓝 (∫ v in M.a..1, SStar v * M.f v)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hsurplus_unif (ε / 2) (half_pos hε)
    refine ⟨R, fun r hr => ?_⟩
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun v => SSeq r v * M.f v) volume M.a 1 :=
      ((hcont_S (θSeq (φ r))).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
    have hi2 : IntervalIntegrable (fun v => SStar v * M.f v) volume M.a 1 :=
      ((hcont_S θstar).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
    rw [← intervalIntegral.integral_sub hi1 hi2]
    calc |∫ v in M.a..1, (SSeq r v * M.f v - SStar v * M.f v)|
        ≤ ∫ v in M.a..1, |SSeq r v * M.f v - SStar v * M.f v| :=
          intervalIntegral.abs_integral_le_integral_abs M.ha1.le
      _ ≤ ∫ v in M.a..1, (ε / 2) * M.f v := by
          apply intervalIntegral.integral_mono_on M.ha1.le (hi1.sub hi2).abs
            ((M.f_intervalIntegrable M.ha1.le le_rfl).const_mul _)
          intro v hv
          have hfnn := M.f_nonneg_Iic hv.2
          rw [← sub_mul, abs_mul, abs_of_nonneg hfnn]
          exact mul_le_mul_of_nonneg_right
            (hsup_diff fun j => hR r hr j v ⟨M.ha0.trans hv.1, hv.2⟩) hfnn
      _ = ε / 2 := by
          rw [intervalIntegral.integral_const_mul, M.integral_f M.ha1.le le_rfl, M.hF_1, M.hF_a]
          ring
      _ < ε := half_lt_self hε
  have hvisit_lim : ∀ j : Fin M.m,
      Tendsto (fun r => ∫ v in M.a..1, (θSeq (φ r)).θ j v * sSeq r j v * M.f v) atTop
        (𝓝 (∫ v in M.a..1, θstar.θ j v * sStar j v * M.f v)) := by
    intro j
    have hrew_r : ∀ r, ∫ v in M.a..1, (θSeq (φ r)).θ j v * sSeq r j v * M.f v =
        sSeq r j 1 - sSeq r j M.a * effDist M (θSeq (φ r)) j M.a -
        ∫ v in M.a..1, alloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v := by
      intro r
      have hcomm : (fun v => (θSeq (φ r)).θ j v * sSeq r j v * M.f v) =
          (fun v => sSeq r j v * ((θSeq (φ r)).θ j v * M.f v)) := by ext v; ring
      rw [hcomm]
      exact integral_surplus_mul_visit_eq M (mechs j) (θSeq (φ r)) j
    have hrew_star : ∫ v in M.a..1, θstar.θ j v * sStar j v * M.f v =
        sStar j 1 - sStar j M.a * effDist M θstar j M.a -
        ∫ v in M.a..1, alloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v := by
      have hcomm : (fun v => θstar.θ j v * sStar j v * M.f v) =
          (fun v => sStar j v * (θstar.θ j v * M.f v)) := by ext v; ring
      rw [hcomm]
      exact integral_surplus_mul_visit_eq M (mechs j) θstar j
    simp_rw [hrew_r]; rw [hrew_star]
    have hs1_lim : Tendsto (fun r => sSeq r j 1) atTop (𝓝 (sStar j 1)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := hsurplus_unif (ε / 2) (half_pos hε)
      exact ⟨R, fun r hr => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hR r hr j 1 ⟨zero_le_one, le_rfl⟩) (half_lt_self hε)⟩
    have hsa_lim : Tendsto (fun r => sSeq r j M.a) atTop (𝓝 (sStar j M.a)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := hsurplus_unif (ε / 2) (half_pos hε)
      exact ⟨R, fun r hr => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hR r hr j M.a ⟨M.ha0, M.ha1.le⟩) (half_lt_self hε)⟩
    have hFa_lim : Tendsto (fun r => effDist M (θSeq (φ r)) j M.a) atTop (𝓝 (effDist M θstar j M.a)) :=
      hF_tendsto j M.a M.ha1.le
    have hprod_lim : Tendsto (fun r => ∫ v in M.a..1,
        alloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v) atTop
        (𝓝 (∫ v in M.a..1, alloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R₁, hR₁⟩ := halloc_unif (ε / 4) (by linarith)
      obtain ⟨R₂, hR₂⟩ := hF_unif (ε / 4) (by linarith)
      refine ⟨max R₁ R₂, fun r hr => ?_⟩
      rw [Real.dist_eq]
      have hi1 : IntervalIntegrable
          (fun v => alloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v)
          volume M.a 1 :=
        (alloc_intervalIntegrable M (mechs j) (effDist M (θSeq (φ r)) j)
          (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx) M.ha1.le le_rfl).mul_continuousOn
          (by rw [uIcc_of_le M.ha1.le]; exact (effDist_continuousOn _ _).mono Icc_subset_Iic_self)
      have hi2 : IntervalIntegrable
          (fun v => alloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v)
          volume M.a 1 :=
        (alloc_intervalIntegrable M (mechs j) (effDist M θstar j)
          (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx) M.ha1.le le_rfl).mul_continuousOn
          (by rw [uIcc_of_le M.ha1.le]; exact (effDist_continuousOn _ _).mono Icc_subset_Iic_self)
      rw [← intervalIntegral.integral_sub hi1 hi2]
      calc |∫ v in M.a..1, (alloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v -
              alloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v)|
          ≤ ∫ v in M.a..1, |alloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v -
              alloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v| :=
            intervalIntegral.abs_integral_le_integral_abs M.ha1.le
        _ ≤ ∫ _ in M.a..1, (ε / 2) := by
            apply intervalIntegral.integral_mono_on M.ha1.le (hi1.sub hi2).abs intervalIntegrable_const
            intro v hv
            have hsplit : alloc M (mechs j) (effDist M (θSeq (φ r)) j) v * effDist M (θSeq (φ r)) j v -
                alloc M (mechs j) (effDist M θstar j) v * effDist M θstar j v =
                (alloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
                  alloc M (mechs j) (effDist M θstar j) v) * effDist M (θSeq (φ r)) j v +
                alloc M (mechs j) (effDist M θstar j) v *
                  (effDist M (θSeq (φ r)) j v - effDist M θstar j v) := by ring
            rw [hsplit]
            have hF1_le : |effDist M (θSeq (φ r)) j v| ≤ 1 := by
              rw [abs_of_nonneg (effDist_nonneg _ _ hv.2)]; exact effDist_le_one _ _ hv.2
            have ha2_le : |alloc M (mechs j) (effDist M θstar j) v| ≤ 1 := by
              rw [abs_of_nonneg (alloc_nonneg M (mechs j) _ (fun x hx => effDist_nonneg _ _ hx) hv.2)]
              exact alloc_le_one M (mechs j) _ (fun x hx => effDist_nonneg _ _ hx)
                (fun x hx => effDist_le_one _ _ hx) hv.2
            have h1 := hR₁ r (le_of_max_le_left hr) j v hv.2
            have h2 := hR₂ r (le_of_max_le_right hr) j v hv.2
            calc |(alloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
                    alloc M (mechs j) (effDist M θstar j) v) * effDist M (θSeq (φ r)) j v +
                  alloc M (mechs j) (effDist M θstar j) v *
                    (effDist M (θSeq (φ r)) j v - effDist M θstar j v)|
                ≤ |(alloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
                    alloc M (mechs j) (effDist M θstar j) v) * effDist M (θSeq (φ r)) j v| +
                  |alloc M (mechs j) (effDist M θstar j) v *
                    (effDist M (θSeq (φ r)) j v - effDist M θstar j v)| := abs_add_le _ _
              _ = |alloc M (mechs j) (effDist M (θSeq (φ r)) j) v -
                    alloc M (mechs j) (effDist M θstar j) v| * |effDist M (θSeq (φ r)) j v| +
                  |alloc M (mechs j) (effDist M θstar j) v| *
                    |effDist M (θSeq (φ r)) j v - effDist M θstar j v| := by rw [abs_mul, abs_mul]
              _ ≤ (ε / 4) * 1 + 1 * (ε / 4) :=
                  add_le_add (mul_le_mul h1 hF1_le (abs_nonneg _) (by linarith))
                    (mul_le_mul ha2_le h2 (abs_nonneg _) zero_le_one)
              _ = ε / 2 := by ring
        _ = (1 - M.a) * (ε / 2) := by simp; ring
        _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right (by linarith [M.ha0]) (by linarith)
        _ < ε := by linarith
    exact (hs1_lim.sub (hsa_lim.mul hFa_lim)).sub hprod_lim
  have hθs_star_int : ∀ j, IntervalIntegrable (fun v => θstar.θ j v * sStar j v * M.f v) volume M.a 1 := by
    intro j
    have hcomm : (fun v => θstar.θ j v * sStar j v * M.f v) =
        (fun v => (θstar.θ j v * M.f v) * sStar j v) := by ext v; ring
    rw [hcomm]
    exact (θstar.mul_f_intervalIntegrable j M.ha1.le le_rfl).mul_continuousOn
      (by rw [uIcc_of_le M.ha1.le]
          exact (surplus_continuousOn M (mechs j) (effDist M θstar j) (vs_effDist_monotoneOn _ _)
            (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx)).mono Icc_subset_Iic_self)
  have hSStar_int : IntervalIntegrable (fun v => SStar v * M.f v) volume M.a 1 :=
    ((hcont_S θstar).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
  have hgap_star_int : IntervalIntegrable
      (fun v => (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v) volume M.a 1 := by
    have hrew : (fun v => (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v) =
        (fun v => SStar v * M.f v - ∑ j : Fin M.m, θstar.θ j v * sStar j v * M.f v) := by
      ext v; rw [sub_mul, Finset.sum_mul]
    rw [hrew]
    exact hSStar_int.sub (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_star_int j)
  have hgap_lim : Tendsto (fun r => ∫ v in M.a..1,
      (SSeq r v - ∑ j : Fin M.m, (θSeq (φ r)).θ j v * sSeq r j v) * M.f v) atTop
      (𝓝 (∫ v in M.a..1, (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v)) := by
    have hrew_seq : ∀ r, ∫ v in M.a..1, (SSeq r v - ∑ j : Fin M.m, (θSeq (φ r)).θ j v * sSeq r j v) * M.f v =
        (∫ v in M.a..1, SSeq r v * M.f v) -
        ∑ j : Fin M.m, ∫ v in M.a..1, (θSeq (φ r)).θ j v * sSeq r j v * M.f v := by
      intro r
      have hθs_r : ∀ j, IntervalIntegrable (fun v => (θSeq (φ r)).θ j v * sSeq r j v * M.f v) volume M.a 1 := by
        intro j
        have hcomm : (fun v => (θSeq (φ r)).θ j v * sSeq r j v * M.f v) =
            (fun v => ((θSeq (φ r)).θ j v * M.f v) * sSeq r j v) := by ext v; ring
        rw [hcomm]
        exact ((θSeq (φ r)).mul_f_intervalIntegrable j M.ha1.le le_rfl).mul_continuousOn
          (by rw [uIcc_of_le M.ha1.le]
              exact (surplus_continuousOn M (mechs j) (effDist M (θSeq (φ r)) j) (vs_effDist_monotoneOn _ _)
                (fun x hx => effDist_nonneg _ _ hx) (fun x hx => effDist_le_one _ _ hx)).mono Icc_subset_Iic_self)
      have hSr_int : IntervalIntegrable (fun v => SSeq r v * M.f v) volume M.a 1 :=
        ((hcont_S (θSeq (φ r))).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
      have hfun : (fun v => (SSeq r v - ∑ j : Fin M.m, (θSeq (φ r)).θ j v * sSeq r j v) * M.f v) =
          (fun v => SSeq r v * M.f v - ∑ j : Fin M.m, (θSeq (φ r)).θ j v * sSeq r j v * M.f v) := by
        ext v; rw [sub_mul, Finset.sum_mul]
      rw [hfun, intervalIntegral.integral_sub hSr_int
            (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_r j),
          intervalIntegral.integral_finsetSum (fun j _ => hθs_r j)]
    have hrew_st : ∫ v in M.a..1, (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v =
        (∫ v in M.a..1, SStar v * M.f v) -
        ∑ j : Fin M.m, ∫ v in M.a..1, θstar.θ j v * sStar j v * M.f v := by
      have hfun : (fun v => (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v) =
          (fun v => SStar v * M.f v - ∑ j : Fin M.m, θstar.θ j v * sStar j v * M.f v) := by
        ext v; rw [sub_mul, Finset.sum_mul]
      rw [hfun, intervalIntegral.integral_sub hSStar_int
            (intervalIntegrable_sum_finset Finset.univ _ fun j _ => hθs_star_int j),
          intervalIntegral.integral_finsetSum (fun j _ => hθs_star_int j)]
    simp_rw [hrew_seq]; rw [hrew_st]
    exact hS_lim.sub (tendsto_sum_finset Finset.univ _ _ fun j _ => hvisit_lim j)
  have hupper_lim : Tendsto (fun r : ℕ => 2 * (1 - M.a) / (((φ r : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun r : ℕ => (((φ r : ℕ) : ℝ) + 1)) atTop atTop := by
      have : Tendsto (fun r : ℕ => ((φ r + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      simpa [Nat.cast_add] using this
    exact tendsto_const_nhds.div_atTop hnat
  have hgap_nonpos : ∫ v in M.a..1, (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v ≤ 0 :=
    le_of_tendsto_of_tendsto' hgap_lim hupper_lim (fun r => hθSeq (φ r))
  have hgap_nn_on : ∀ v ∈ Icc M.a 1,
      0 ≤ (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v := by
    intro v hv
    apply mul_nonneg _ (M.hf_pos v hv).le
    have hle : ∑ j : Fin M.m, θstar.θ j v * sStar j v ≤ ∑ j : Fin M.m, θstar.θ j v * SStar v :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun l => sStar l v) (Finset.mem_univ j))
          (θstar.hnonneg j v)
    rw [← Finset.sum_mul, θstar.hsum v hv, one_mul] at hle
    linarith
  have hgap_eq_zero : ∫ v in Ioc M.a 1,
      (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v = 0 := by
    rw [← intervalIntegral.integral_of_le M.ha1.le]
    exact le_antisymm hgap_nonpos (intervalIntegral.integral_nonneg M.ha1.le hgap_nn_on)
  have hgap_ae_zero : ∀ᵐ v ∂(volume.restrict (Ioc M.a 1)),
      (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v = 0 := by
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc M.a 1)]
        (fun v => (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v) := by
      change ∀ᵐ v ∂(volume.restrict (Ioc M.a 1)),
        0 ≤ (SStar v - ∑ j : Fin M.m, θstar.θ j v * sStar j v) * M.f v
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun v hv => hgap_nn_on v (Ioc_subset_Icc_self hv)
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_ae hgap_star_int.1).mp hgap_eq_zero
  unfold IsSR
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hgap_ae_zero
  have hne_a : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
  filter_upwards [hgap_ae_zero, hne_a] with v hv hva hv_Icc j k hθj_pos
  have hv_Ioc : v ∈ Ioc M.a 1 := ⟨lt_of_le_of_ne hv_Icc.1 (Ne.symm hva), hv_Icc.2⟩
  have hzero := hv hv_Ioc
  have hfpos : 0 < M.f v := M.hf_pos v hv_Icc
  have hdiff0 : SStar v - ∑ l : Fin M.m, θstar.θ l v * sStar l v = 0 :=
    (mul_eq_zero.mp hzero).resolve_right hfpos.ne'
  have hsum_zero : ∑ l : Fin M.m, θstar.θ l v * (SStar v - sStar l v) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, θstar.hsum v hv_Icc, one_mul]
    exact hdiff0
  have hterm_nn : ∀ l ∈ Finset.univ, 0 ≤ θstar.θ l v * (SStar v - sStar l v) := fun l _ =>
    mul_nonneg (θstar.hnonneg l v)
      (sub_nonneg.mpr (Finset.le_sup' (fun r => sStar r v) (Finset.mem_univ l)))
  have hj_term_zero : θstar.θ j v * (SStar v - sStar j v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero j (Finset.mem_univ j)
  have hSj : SStar v = sStar j v := by
    have := (mul_eq_zero.mp hj_term_zero).resolve_left hθj_pos.ne'
    linarith
  have hk_le : sStar k v ≤ SStar v := Finset.le_sup' (fun r => sStar r v) (Finset.mem_univ k)
  linarith

/-- **Proposition 1 (General SR & Potential-Maximizer Existence)**:
For ANY market `M` and ANY profile of standard-auction reserves `r : Fin M.m → ℝ` in `[0, 1]`,
there exists a visit strategy `θ : VisitStrategy M` that is sequentially rational under
`SPA(r_j)` and maximizes the welfare potential `potential M r`. -/
theorem prop1_sr_exists (M : Market) (r : Fin M.m → ℝ)
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) :
    ∃ θ : VisitStrategy M,
      IsSR M (fun j => SPA (r j) (hr0 j) (hr1 j)) θ ∧
      ∀ θ' : VisitStrategy M, potential M r θ' ≤ potential M r θ := by
  obtain ⟨θ, hSR⟩ := prop2_sr_exists M (fun j => SPA (r j) (hr0 j) (hr1 j))
  exact ⟨θ, hSR, (prop1_sr_iff_max_potential M r hr0 hr1 θ).mp hSR⟩

end GeneralSRExistence

/-!
## Part 3: Definition 1 Stage-3 Priority-Order Vickrey Game → Equations (2)–(3)
-/

section PriorityOrderVickrey

/-! ### Ironed Bid Score and Ex-Post Mechanism -/

/-- Ironed bid score for a hierarchical mechanism `(r, P)`: bids strictly inside a pool
`(α, β)` are mapped to its midpoint `(α + β) / 2`, while bids outside all pools retain
their own value. -/
noncomputable def ironedBid (mech : HierarchicalMech) (x : ℝ) : ℝ :=
  match mech.pools.find? (fun I => decide (I.α < x ∧ x < I.β)) with
  | some I => (I.α + I.β) / 2
  | none => x

lemma ironedBid_in_pool (mech : HierarchicalMech) {I : Pool} (hI : I ∈ mech.pools)
    {x : ℝ} (hx : x ∈ Ioo I.α I.β) :
    ironedBid mech x = (I.α + I.β) / 2 := by
  unfold ironedBid
  cases hfind : mech.pools.find? (fun J => decide (J.α < x ∧ x < J.β)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind I hI
    simp [hx.1, hx.2] at hfalse
  | some J =>
    have hJmem := List.mem_of_find?_eq_some hfind
    have hJpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hJpred
    have hIJ : J = I := by
      by_contra hne
      have hdisj : J.β ≤ I.α ∨ I.β ≤ J.α := by
        have hp := mech.hpools_disj
        rw [List.pairwise_iff_getElem] at hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hI
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hJmem
        rcases lt_trichotomy j i with hlt | heq | hgt
        · exact hp j i hj hi hlt
        · subst heq; exact absurd rfl hne
        · exact (hp i j hi hj hgt).symm
      rcases hdisj with h | h <;> linarith [hx.1, hx.2, hJpred.1, hJpred.2]
    subst hIJ; rfl

lemma ironedBid_off_pools (mech : HierarchicalMech) {x : ℝ}
    (hoff : ∀ I ∈ mech.pools, ¬ (I.α < x ∧ x < I.β)) :
    ironedBid mech x = x := by
  unfold ironedBid
  have hnone : mech.pools.find? (fun I => decide (I.α < x ∧ x < I.β)) = none := by
    rw [List.find?_eq_none]
    intro I hI; simp [hoff I hI]
  rw [hnone]

private lemma pool_disj_of_ne (mech : HierarchicalMech) {I J : Pool}
    (hI : I ∈ mech.pools) (hJ : J ∈ mech.pools) (hne : I ≠ J) :
    I.β ≤ J.α ∨ J.β ≤ I.α := by
  have hp := mech.hpools_disj
  rw [List.pairwise_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hI
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hJ
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact hp i j hi hj hlt
  · subst heq; exact absurd rfl hne
  · exact (hp j i hj hi hgt).symm

lemma ironedBid_monotone (mech : HierarchicalMech) : Monotone (ironedBid mech) := by
  intro x y hxy
  by_cases hx : ∃ I ∈ mech.pools, I.α < x ∧ x < I.β
  · obtain ⟨I, hI, hx1, hx2⟩ := hx
    rw [ironedBid_in_pool mech hI ⟨hx1, hx2⟩]
    by_cases hy : ∃ J ∈ mech.pools, J.α < y ∧ y < J.β
    · obtain ⟨J, hJ, hy1, hy2⟩ := hy
      rw [ironedBid_in_pool mech hJ ⟨hy1, hy2⟩]
      by_cases hIJ : I = J
      · subst hIJ; exact le_rfl
      · rcases pool_disj_of_ne mech hI hJ hIJ with h | h <;> linarith [I.hαβ, J.hαβ]
    · push Not at hy
      rw [ironedBid_off_pools mech (fun J hJ h => not_le.mpr h.2 (hy J hJ h.1))]
      have hβy : I.β ≤ y := hy I hI (lt_of_lt_of_le hx1 hxy)
      linarith [I.hαβ]
  · push Not at hx
    rw [ironedBid_off_pools mech (fun I hI h => not_le.mpr h.2 (hx I hI h.1))]
    by_cases hy : ∃ J ∈ mech.pools, J.α < y ∧ y < J.β
    · obtain ⟨J, hJ, hy1, hy2⟩ := hy
      rw [ironedBid_in_pool mech hJ ⟨hy1, hy2⟩]
      have hxα : x ≤ J.α := by
        by_contra hlt; push Not at hlt
        have := hx J hJ hlt
        linarith
      linarith [J.hαβ]
    · push Not at hy
      rw [ironedBid_off_pools mech (fun J hJ h => not_le.mpr h.2 (hy J hJ h.1))]
      exact hxy

private lemma pool_endpoints_off_pools (mech : HierarchicalMech) {I : Pool} (hI : I ∈ mech.pools) :
    (∀ J ∈ mech.pools, ¬ (J.α < I.α ∧ I.α < J.β)) ∧
    (∀ J ∈ mech.pools, ¬ (J.α < I.β ∧ I.β < J.β)) := by
  constructor
  · intro J hJ h
    by_cases hIJ : I = J
    · subst hIJ; linarith [h.1]
    · rcases pool_disj_of_ne mech hI hJ hIJ with hle | hle <;> linarith [I.hαβ, h.1, h.2]
  · intro J hJ h
    by_cases hIJ : I = J
    · subst hIJ; linarith [h.2]
    · rcases pool_disj_of_ne mech hI hJ hIJ with hle | hle <;> linarith [I.hαβ, h.1, h.2]

private lemma ironedBid_lt_in_pool_iff (mech : HierarchicalMech) {I : Pool} (hI : I ∈ mech.pools)
    {v : ℝ} (hv : v ∈ Ioo I.α I.β) (x : ℝ) :
    ironedBid mech x < ironedBid mech v ↔ x ≤ I.α := by
  rw [ironedBid_in_pool mech hI hv]
  have hend := pool_endpoints_off_pools mech hI
  constructor
  · intro hlt
    by_contra hx; push Not at hx
    rcases lt_or_ge x I.β with hxβ | hβx
    · rw [ironedBid_in_pool mech hI ⟨hx, hxβ⟩] at hlt; linarith
    · have hge := ironedBid_monotone mech hβx
      rw [ironedBid_off_pools mech hend.2] at hge
      linarith [I.hαβ]
  · intro hxα
    have hle := ironedBid_monotone mech hxα
    rw [ironedBid_off_pools mech hend.1] at hle
    linarith [I.hαβ]

private lemma ironedBid_le_in_pool_iff (mech : HierarchicalMech) {I : Pool} (hI : I ∈ mech.pools)
    {v : ℝ} (hv : v ∈ Ioo I.α I.β) (x : ℝ) :
    ironedBid mech x ≤ ironedBid mech v ↔ x < I.β := by
  rw [ironedBid_in_pool mech hI hv]
  have hend := pool_endpoints_off_pools mech hI
  constructor
  · intro hle
    by_contra hβx; push Not at hβx
    have hge := ironedBid_monotone mech hβx
    rw [ironedBid_off_pools mech hend.2] at hge
    linarith [I.hαβ]
  · intro hxβ
    rcases le_or_gt x I.α with hxα | hαx
    · have hle := ironedBid_monotone mech hxα
      rw [ironedBid_off_pools mech hend.1] at hle
      linarith [I.hαβ]
    · rw [ironedBid_in_pool mech hI ⟨hαx, hxβ⟩]

private lemma ironedBid_lt_off_pools_iff (mech : HierarchicalMech) {v : ℝ}
    (hoff : ∀ I ∈ mech.pools, ¬ (I.α < v ∧ v < I.β)) (x : ℝ) :
    ironedBid mech x < ironedBid mech v ↔ x < v := by
  rw [ironedBid_off_pools mech hoff]
  constructor
  · intro hlt
    by_contra hvx; push Not at hvx
    have hge := ironedBid_monotone mech hvx
    rw [ironedBid_off_pools mech hoff] at hge
    linarith
  · intro hxv
    by_cases hx : ∃ I ∈ mech.pools, I.α < x ∧ x < I.β
    · obtain ⟨I, hI, hx1, hx2⟩ := hx
      rw [ironedBid_in_pool mech hI ⟨hx1, hx2⟩]
      have hβv : I.β ≤ v := by
        by_contra hvβ; push Not at hvβ
        exact hoff I hI ⟨hx1.trans hxv, hvβ⟩
      linarith [I.hαβ]
    · push Not at hx
      rw [ironedBid_off_pools mech (fun I hI h => not_le.mpr h.2 (hx I hI h.1))]
      exact hxv

private lemma ironedBid_gt_off_pools_iff (mech : HierarchicalMech) {v : ℝ}
    (hoff : ∀ I ∈ mech.pools, ¬ (I.α < v ∧ v < I.β)) (x : ℝ) :
    ironedBid mech v < ironedBid mech x ↔ v < x := by
  rw [ironedBid_off_pools mech hoff]
  constructor
  · intro hlt
    by_contra hxv; push Not at hxv
    have hle := ironedBid_monotone mech hxv
    rw [ironedBid_off_pools mech hoff] at hle
    linarith
  · intro hvx
    by_cases hx : ∃ I ∈ mech.pools, I.α < x ∧ x < I.β
    · obtain ⟨I, hI, hx1, hx2⟩ := hx
      rw [ironedBid_in_pool mech hI ⟨hx1, hx2⟩]
      have hvα : v ≤ I.α := by
        by_contra hαv; push Not at hαv
        exact hoff I hI ⟨hαv, hvx.trans hx2⟩
      linarith [I.hαβ]
    · push Not at hx
      rw [ironedBid_off_pools mech (fun I hI h => not_le.mpr h.2 (hx I hI h.1))]
      exact hvx

private lemma ironedBid_measurable (mech : HierarchicalMech) : Measurable (ironedBid mech) := by
  suffices h : ∀ L : List Pool,
      Measurable (fun x : ℝ =>
        match L.find? (fun I => decide (I.α < x ∧ x < I.β)) with
        | some I => (I.α + I.β) / 2
        | none => x) from h mech.pools
  intro L
  induction L with
  | nil => exact measurable_id
  | cons I rest ih =>
    have hrew : (fun x : ℝ =>
        match (I :: rest).find? (fun J => decide (J.α < x ∧ x < J.β)) with
        | some J => (J.α + J.β) / 2
        | none => x) =
        (fun x : ℝ =>
          if x ∈ Ioo I.α I.β then (I.α + I.β) / 2
          else match rest.find? (fun J => decide (J.α < x ∧ x < J.β)) with
            | some J => (J.α + J.β) / 2
            | none => x) := by
      ext x
      simp only [List.find?_cons, mem_Ioo]
      by_cases hx : I.α < x ∧ x < I.β
      · simp [hx]
      · simp [hx]
    rw [hrew]
    exact Measurable.ite measurableSet_Ioo measurable_const ih

/-- Ex-post winning condition for buyer `i` under hierarchical mechanism `mech`,
bid profile `b : Fin n → ℝ`, and priority permutation `π : Equiv.Perm (Fin n)`.
Non-visitors submit bids strictly below `0 ≤ mech.r`. -/
def priorityWins {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  mech.r ≤ b i ∧
  ∀ j : Fin n, j ≠ i →
    b j < mech.r ∨
    ironedBid mech (b j) < ironedBid mech (b i) ∨
    (ironedBid mech (b j) = ironedBid mech (b i) ∧ π j < π i)

/-- Ex-post winning indicator `∈ {0, 1}` in the priority-order Vickrey mechanism. -/
noncomputable def exPostWin {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  if priorityWins mech b π i then 1 else 0

/-- Critical bid threshold required for buyer `i` to beat rival `j`. -/
noncomputable def rivalThreshold {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  if b j < mech.r then mech.r
  else
    match mech.pools.find? (fun I => decide (I.α < b j ∧ b j < I.β)) with
    | some I => if π j < π i then I.α else I.β
    | none => b j

/-- Vickrey critical threshold bid `T_i(b_{-i}, π)` for buyer `i`. -/
noncomputable def exPostThreshold {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  (Finset.univ.erase i).fold max mech.r (rivalThreshold mech b π i)

/-- Ex-post Vickrey payment `p_i(b, π) = T_i(b_{-i}, π) * exPostWin(b, π, i)`. -/
noncomputable def exPostPay {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  exPostThreshold mech b π i * exPostWin mech b π i

lemma priorityVickrey_atMostOne_winner {n : ℕ} (mech : HierarchicalMech)
    (b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hi : priorityWins mech b π i) (hj : priorityWins mech b π j) : i = j := by
  by_contra hne
  have h1 := hi.2 j (Ne.symm hne)
  have h2 := hj.2 i hne
  rcases h1 with h1 | h1 | ⟨h1e, h1p⟩
  · linarith [hj.1]
  · rcases h2 with h2 | h2 | ⟨h2e, _⟩
    · linarith [hi.1]
    · linarith
    · linarith
  · rcases h2 with h2 | h2 | ⟨_, h2p⟩
    · linarith [hi.1]
    · linarith
    · exact absurd (lt_trans h1p h2p) (lt_irrefl _)

lemma priorityVickrey_exPostWin_mem {n : ℕ} (mech : HierarchicalMech)
    (b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    exPostWin mech b π i = 0 ∨ exPostWin mech b π i = 1 := by
  unfold exPostWin; split_ifs <;> simp

private lemma le_fold_max_init {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) (f : α → ℝ) :
    c ≤ s.fold max c f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)

private lemma le_fold_max_of_mem {α : Type*} [DecidableEq α] {s : Finset α} (c : ℝ) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : f a ≤ s.fold max c f := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty a ha).elim
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma fold_max_lt_iff {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) (f : α → ℝ)
    (x : ℝ) : s.fold max c f < x ↔ c < x ∧ ∀ a ∈ s, f a < x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_lt_iff, ih]
    constructor
    · rintro ⟨hfa, hc, hs⟩
      refine ⟨hc, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hmem
      · exact hfa
      · exact hs b hmem
    · rintro ⟨hc, hall⟩
      exact ⟨hall a (Finset.mem_insert_self a s), hc,
        fun b hb => hall b (Finset.mem_insert_of_mem hb)⟩

private lemma lt_fold_max_iff {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) (f : α → ℝ)
    (x : ℝ) : x < s.fold max c f ↔ x < c ∨ ∃ a ∈ s, x < f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, lt_max_iff, ih]
    constructor
    · rintro (h | hc | ⟨b, hb, hfb⟩)
      · exact Or.inr ⟨a, Finset.mem_insert_self a s, h⟩
      · exact Or.inl hc
      · exact Or.inr ⟨b, Finset.mem_insert_of_mem hb, hfb⟩
    · rintro (hc | ⟨b, hb, hfb⟩)
      · exact Or.inr (Or.inl hc)
      · rcases Finset.mem_insert.mp hb with rfl | hmem
        · exact Or.inl hfb
        · exact Or.inr (Or.inr ⟨b, hmem, hfb⟩)

lemma exPostThreshold_ge_r {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    mech.r ≤ exPostThreshold mech b π i :=
  le_fold_max_init _ _ _

lemma exPostThreshold_update_self {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) (x : ℝ) :
    exPostThreshold mech (Function.update b i x) π i = exPostThreshold mech b π i := by
  unfold exPostThreshold
  have hfold_congr : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ),
      (∀ j ∈ s, f j = g j) → s.fold max mech.r f = s.fold max mech.r g := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha,
          hfg a (Finset.mem_insert_self a s),
          ih fun j hj => hfg j (Finset.mem_insert_of_mem hj)]
  refine hfold_congr _ _ _ fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [rivalThreshold, Function.update_of_ne hji]

private lemma priorityWins_of_gt_threshold {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) {x : ℝ} (hx : exPostThreshold mech b π i < x) :
    priorityWins mech (Function.update b i x) π i := by
  rw [exPostThreshold, fold_max_lt_iff] at hx
  refine ⟨by simp [hx.1.le], fun j hji => ?_⟩
  have hlt := hx.2 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  rw [Function.update_self, Function.update_of_ne hji]
  unfold rivalThreshold at hlt
  by_cases hjr : b j < mech.r
  · exact Or.inl hjr
  · simp only [hjr, ↓reduceIte] at hlt
    cases hfind : mech.pools.find? (fun I => decide (I.α < b j ∧ b j < I.β)) with
    | none =>
      rw [hfind] at hlt
      have hoff : ∀ I ∈ mech.pools, ¬ (I.α < b j ∧ b j < I.β) := by
        intro I hI h
        have hfalse := List.find?_eq_none.mp hfind I hI
        simp [h.1, h.2] at hfalse
      exact Or.inr (Or.inl ((ironedBid_gt_off_pools_iff mech hoff x).mpr hlt))
    | some I =>
      rw [hfind] at hlt
      have hI := List.mem_of_find?_eq_some hfind
      have hJpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hJpred
      split_ifs at hlt with hπ
      · -- `π j < π i` and `I.α < x`
        rcases lt_or_ge x I.β with hxβ | hβx
        · rw [ironedBid_in_pool mech hI hJpred, ironedBid_in_pool mech hI ⟨hlt, hxβ⟩]
          exact Or.inr (Or.inr ⟨rfl, hπ⟩)
        · have hnotle : ¬ ironedBid mech x ≤ ironedBid mech (b j) := by
            rw [ironedBid_le_in_pool_iff mech hI hJpred]; linarith
          exact Or.inr (Or.inl (lt_of_not_ge hnotle))
      · -- `π i < π j` and `I.β < x`
        have hnotle : ¬ ironedBid mech x ≤ ironedBid mech (b j) := by
          rw [ironedBid_le_in_pool_iff mech hI hJpred]; linarith
        exact Or.inr (Or.inl (lt_of_not_ge hnotle))

private lemma not_priorityWins_of_lt_threshold {n : ℕ} (mech : HierarchicalMech) (b : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) {x : ℝ} (hx : x < exPostThreshold mech b π i) :
    ¬ priorityWins mech (Function.update b i x) π i := by
  rw [exPostThreshold, lt_fold_max_iff] at hx
  intro hwin
  rcases hx with hxr | ⟨j, hj, hlt⟩
  · have := hwin.1; rw [Function.update_self] at this; linarith
  · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hbeat := hwin.2 j hji
    rw [Function.update_self, Function.update_of_ne hji] at hbeat
    unfold rivalThreshold at hlt
    by_cases hjr : b j < mech.r
    · simp only [hjr, ↓reduceIte] at hlt
      have := hwin.1; rw [Function.update_self] at this; linarith
    · simp only [hjr, ↓reduceIte] at hlt
      rcases hbeat with hjr' | hstrict | ⟨heq, hπ⟩
      · exact hjr hjr'
      · cases hfind : mech.pools.find? (fun I => decide (I.α < b j ∧ b j < I.β)) with
        | none =>
          rw [hfind] at hlt
          have hoff : ∀ I ∈ mech.pools, ¬ (I.α < b j ∧ b j < I.β) := by
            intro I hI h
            have hfalse := List.find?_eq_none.mp hfind I hI
            simp [h.1, h.2] at hfalse
          have := (ironedBid_gt_off_pools_iff mech hoff x).mp hstrict
          linarith
        | some I =>
          rw [hfind] at hlt
          have hI := List.mem_of_find?_eq_some hfind
          have hJpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hJpred
          have hxβ : x < I.β := by
            split_ifs at hlt
            · exact hlt.trans I.hαβ
            · exact hlt
          have hle := (ironedBid_le_in_pool_iff mech hI hJpred x).mpr hxβ
          linarith
      · cases hfind : mech.pools.find? (fun I => decide (I.α < b j ∧ b j < I.β)) with
        | none =>
          rw [hfind] at hlt
          have hoff : ∀ I ∈ mech.pools, ¬ (I.α < b j ∧ b j < I.β) := by
            intro I hI h
            have hfalse := List.find?_eq_none.mp hfind I hI
            simp [h.1, h.2] at hfalse
          have hlt' := (ironedBid_lt_off_pools_iff mech hoff x).mpr hlt
          linarith
        | some I =>
          rw [hfind] at hlt
          have hI := List.mem_of_find?_eq_some hfind
          have hJpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hJpred
          simp only [hπ, ↓reduceIte] at hlt
          have hlt' := (ironedBid_lt_in_pool_iff mech hI hJpred x).mpr hlt.le
          linarith

/-- **Weakly Dominant Strategy Truthfulness (DSIC)** of the Stage-3 Priority-Order Vickrey
Mechanism (Definition 1): for every priority order `π`, rival profile `b`, true valuation `v_i`,
and alternative report `b_i`, truthful bidding maximizes buyer `i`'s ex-post utility. -/
theorem priorityVickrey_DSIC {n : ℕ} (mech : HierarchicalMech)
    (b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) (v_i b_i : ℝ) :
    v_i * exPostWin mech (Function.update b i b_i) π i -
      exPostPay mech (Function.update b i b_i) π i ≤
    v_i * exPostWin mech (Function.update b i v_i) π i -
      exPostPay mech (Function.update b i v_i) π i := by
  let T := exPostThreshold mech b π i
  have hLHS : v_i * exPostWin mech (Function.update b i b_i) π i -
      exPostPay mech (Function.update b i b_i) π i =
      (v_i - T) * exPostWin mech (Function.update b i b_i) π i := by
    unfold exPostPay; rw [exPostThreshold_update_self]; ring
  have hRHS : v_i * exPostWin mech (Function.update b i v_i) π i -
      exPostPay mech (Function.update b i v_i) π i =
      (v_i - T) * exPostWin mech (Function.update b i v_i) π i := by
    unfold exPostPay; rw [exPostThreshold_update_self]; ring
  rw [hLHS, hRHS]
  have hwb : 0 ≤ exPostWin mech (Function.update b i b_i) π i ∧
      exPostWin mech (Function.update b i b_i) π i ≤ 1 := by
    rcases priorityVickrey_exPostWin_mem mech (Function.update b i b_i) π i with h | h <;>
      rw [h] <;> norm_num
  rcases lt_trichotomy T v_i with hlt | heq | hgt
  · have hwin : exPostWin mech (Function.update b i v_i) π i = 1 := by
      unfold exPostWin; simp [priorityWins_of_gt_threshold mech b π i hlt]
    rw [hwin, mul_one]
    exact mul_le_of_le_one_right (by linarith) hwb.2
  · rw [heq, sub_self, zero_mul, zero_mul]
  · have hlos : exPostWin mech (Function.update b i v_i) π i = 0 := by
      unfold exPostWin; simp [not_priorityWins_of_lt_threshold mech b π i hgt]
    rw [hlos, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hwb.1

/-- **Ex-Post Envelope Identity**: for every `v_i ≥ 0`, rival profile `b`, and priority `π`,
ex-post truthful surplus equals the integral of the ex-post winning indicator over `[0, v_i]`. -/
theorem priorityVickrey_exPost_envelope {n : ℕ} (mech : HierarchicalMech)
    (b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) {v_i : ℝ} (hv0 : 0 ≤ v_i) :
    v_i * exPostWin mech (Function.update b i v_i) π i -
      exPostPay mech (Function.update b i v_i) π i =
    ∫ u in (0 : ℝ)..v_i, exPostWin mech (Function.update b i u) π i := by
  let T := exPostThreshold mech b π i
  have hT0 : 0 ≤ T := mech.hr0.trans (exPostThreshold_ge_r mech b π i)
  have hLHS : v_i * exPostWin mech (Function.update b i v_i) π i -
      exPostPay mech (Function.update b i v_i) π i =
      (v_i - T) * exPostWin mech (Function.update b i v_i) π i := by
    unfold exPostPay; rw [exPostThreshold_update_self]; ring
  rw [hLHS]
  rcases le_or_gt v_i T with hle | hlt
  · have hcongr : ∫ u in (0 : ℝ)..v_i, exPostWin mech (Function.update b i u) π i =
        ∫ _ in (0 : ℝ)..v_i, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ v_i := by simp [ae_iff]
      filter_upwards [hne] with u hu hmem
      rw [uIoc_of_le hv0] at hmem
      have huT : u < T := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hu) hle
      unfold exPostWin
      simp [not_priorityWins_of_lt_threshold mech b π i huT]
    rw [hcongr, intervalIntegral.integral_zero]
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · ring
    · unfold exPostWin
      simp [not_priorityWins_of_lt_threshold mech b π i hlt']
  · have hwin : exPostWin mech (Function.update b i v_i) π i = 1 := by
      unfold exPostWin; simp [priorityWins_of_gt_threshold mech b π i hlt]
    rw [hwin, mul_one]
    have h1 : ∫ u in (0 : ℝ)..T, exPostWin mech (Function.update b i u) π i = 0 := by
      have hcongr : ∫ u in (0 : ℝ)..T, exPostWin mech (Function.update b i u) π i =
          ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ u : ℝ ∂volume, u ≠ T := by simp [ae_iff]
        filter_upwards [hne] with u hu hmem
        rw [uIoc_of_le hT0] at hmem
        unfold exPostWin
        simp [not_priorityWins_of_lt_threshold mech b π i (lt_of_le_of_ne hmem.2 hu)]
      rw [hcongr]; simp
    have h2 : ∫ u in T..v_i, exPostWin mech (Function.update b i u) π i = v_i - T := by
      have hcongr : ∫ u in T..v_i, exPostWin mech (Function.update b i u) π i =
          ∫ _ in T..v_i, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with u hmem
        rw [uIoc_of_le hlt.le] at hmem
        unfold exPostWin
        simp [priorityWins_of_gt_threshold mech b π i hmem.1]
      rw [hcongr]; simp
    have hint1 : IntervalIntegrable (fun u => exPostWin mech (Function.update b i u) π i) volume 0 T := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ u ∂(volume.restrict (uIoc 0 T)), (0 : ℝ) = exPostWin mech (Function.update b i u) π i
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ T := by simp [ae_iff]
      filter_upwards [hne] with u hu hmem
      rw [uIoc_of_le hT0] at hmem
      unfold exPostWin
      simp [not_priorityWins_of_lt_threshold mech b π i (lt_of_le_of_ne hmem.2 hu)]
    have hint2 : IntervalIntegrable (fun u => exPostWin mech (Function.update b i u) π i) volume T v_i := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
      change ∀ᵐ u ∂(volume.restrict (uIoc T v_i)), (1 : ℝ) = exPostWin mech (Function.update b i u) π i
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with u hmem
      rw [uIoc_of_le hlt.le] at hmem
      unfold exPostWin
      simp [priorityWins_of_gt_threshold mech b π i hmem.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2, zero_add]

/-! ### Rival Effective-Bid Distribution and Interim Expectation Bridge -/

/-- Effective-bid probability measure of a single rival at seller `j` under visit strategy `θ`:
atom `F_j(a)` at `-1` (representing non-visit, strictly below any reserve `r ≥ 0`) plus
continuous density `θ_j(u) f(u)` on `[a, 1]`. -/
noncomputable def rivalBidMeasure (M : Market) (θ : VisitStrategy M) (j : Fin M.m) : Measure ℝ :=
  ENNReal.ofReal (effDist M θ j M.a) • Measure.dirac (-1 : ℝ) +
    volume.withDensity (fun u =>
      ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u))

/-- Product probability measure of `M.n` i.i.d. rival effective bids at seller `j`. -/
noncomputable def rivalBidProdMeasure (M : Market) (θ : VisitStrategy M) (j : Fin M.m) :
    Measure (Fin M.n → ℝ) :=
  Measure.pi (fun _ : Fin M.n => rivalBidMeasure M θ j)

private lemma rivalBidDensity_measurable (M : Market) (θ : VisitStrategy M) (j : Fin M.m) :
    Measurable (fun u => ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u)) :=
  (((θ.hmeas j).mul (fExt_continuous M).measurable).indicator measurableSet_Icc).ennreal_ofReal

private lemma rivalBidMeasure_withDensity_Ioc (M : Market) (θ : VisitStrategy M) (j : Fin M.m)
    {v : ℝ} (hva : M.a ≤ v) (hv1 : v ≤ 1) :
    volume.withDensity (fun u =>
      ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u)) (Ioc M.a v) =
    ENNReal.ofReal (effDist M θ j v - effDist M θ j M.a) := by
  rw [withDensity_apply _ measurableSet_Ioc]
  have hcongr : ∫⁻ u in Ioc M.a v,
      ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u) =
      ∫⁻ u in Ioc M.a v, ENNReal.ofReal (θ.θ j u * M.f u) := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hu_Icc : u ∈ Icc M.a 1 := ⟨hu.1.le, hu.2.trans hv1⟩
    simp [Set.indicator_of_mem hu_Icc, fExt_eq_on_Icc M hu_Icc]
  rw [hcongr]
  have hint : IntegrableOn (fun u => θ.θ j u * M.f u) (Ioc M.a v) volume :=
    (θ.mul_f_intervalIntegrable j M.ha1.le hv1).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc M.a v)] (fun u => θ.θ j u * M.f u) := by
    change ∀ᵐ u ∂(volume.restrict (Ioc M.a v)), 0 ≤ θ.θ j u * M.f u
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun u hu =>
      mul_nonneg (θ.hnonneg j u) (M.f_nonneg_Iic (hu.2.trans hv1))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hva, ← effDist_sub θ j M.ha1.le hv1]

lemma rivalBidMeasure_apply_Iio (M : Market) (θ : VisitStrategy M) (j : Fin M.m)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    rivalBidMeasure M θ j (Iio v) = ENNReal.ofReal (effDist M θ j v) := by
  unfold rivalBidMeasure
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdirac : Measure.dirac (-1 : ℝ) (Iio v) = 1 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    have hmem : (-1 : ℝ) ∈ Iio v := by simp; linarith
    simp [hmem]
  rw [hdirac, mul_one]
  by_cases hva : v ≤ M.a
  · have hdens0 : volume.withDensity (fun u =>
        ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u)) (Iio v) = 0 := by
      rw [withDensity_apply _ measurableSet_Iio]
      have h0 : ∀ u ∈ Iio v,
          ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u) = 0 := by
        intro u hu
        have hnot : u ∉ Icc M.a 1 := fun h => by linarith [mem_Iio.mp hu, h.1]
        simp [Set.indicator_of_notMem hnot]
      rw [setLIntegral_congr_fun measurableSet_Iio h0]; simp
    rw [hdens0, add_zero, effDist_const_below_a θ j hva]
  · push Not at hva
    have hdens : volume.withDensity (fun u =>
        ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u)) (Iio v) =
        volume.withDensity (fun u =>
          ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u)) (Ioc M.a v) := by
      rw [withDensity_apply _ measurableSet_Iio, withDensity_apply _ measurableSet_Ioc]
      have h1 : ∫⁻ u in Iio v,
          ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u) =
          ∫⁻ u in Ico M.a v,
          ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u) := by
        rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ico]
        congr 1; ext u
        by_cases hu : u ∈ Ico M.a v
        · have hu' : u ∈ Iio v := hu.2
          simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        · simp only [Set.indicator_of_notMem hu]
          by_cases hu' : u ∈ Iio v
          · have hnot : u ∉ Icc M.a 1 := fun h => hu ⟨h.1, hu'⟩
            simp [Set.indicator_of_mem hu', Set.indicator_of_notMem hnot]
          · simp [Set.indicator_of_notMem hu']
      rw [h1]
      exact setLIntegral_congr (Ico_ae_eq_Ioc)
    rw [hdens, rivalBidMeasure_withDensity_Ioc M θ j hva.le hv1,
        ← ENNReal.ofReal_add (effDist_nonneg θ j M.ha1.le) (effDist_le_F_diff θ j hva.le hv1).1]
    congr 1; ring

lemma rivalBidMeasure_singleton (M : Market) (θ : VisitStrategy M) (j : Fin M.m)
    {v : ℝ} (hv0 : 0 ≤ v) :
    rivalBidMeasure M θ j {v} = 0 := by
  unfold rivalBidMeasure
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Measure.dirac (-1 : ℝ) {v} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton v)]
    have hne : (-1 : ℝ) ∉ ({v} : Set ℝ) := by simp; linarith
    simp [hne]
  have h2 : volume.withDensity (fun u =>
      ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u)) {v} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton v), setLIntegral_measure_zero _ _ (by simp)]
  rw [h1, mul_zero, h2, add_zero]

lemma rivalBidMeasure_apply_Iic (M : Market) (θ : VisitStrategy M) (j : Fin M.m)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    rivalBidMeasure M θ j (Iic v) = ENNReal.ofReal (effDist M θ j v) := by
  have hunion : Iic v = Iio v ∪ {v} := Iio_union_right.symm
  have hdisj : Disjoint (Iio v) {v} := by
    rw [Set.disjoint_singleton_right]; simp
  rw [hunion, measure_union hdisj (measurableSet_singleton v),
      rivalBidMeasure_apply_Iio M θ j hv0 hv1, rivalBidMeasure_singleton M θ j hv0, add_zero]

lemma rivalBidMeasure_univ (M : Market) (θ : VisitStrategy M) (j : Fin M.m) :
    rivalBidMeasure M θ j Set.univ = 1 := by
  unfold rivalBidMeasure
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  have hdens : volume.withDensity (fun u =>
      ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u)) Set.univ =
      volume.withDensity (fun u =>
        ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u)) (Ioc M.a 1) := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Ioc]
    have h1 : ∫⁻ u in Set.univ,
        ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u) =
        ∫⁻ u in Icc M.a 1,
        ENNReal.ofReal ((Icc M.a 1).indicator (fun t => θ.θ j t * fExt M t) u) := by
      rw [Measure.restrict_univ, ← lintegral_indicator measurableSet_Icc]
      congr 1; ext u
      by_cases hu : u ∈ Icc M.a 1 <;> simp [hu]
    rw [h1]
    exact setLIntegral_congr Ioc_ae_eq_Icc.symm
  rw [hdens, rivalBidMeasure_withDensity_Ioc M θ j M.ha1.le le_rfl, vs_effDist_one,
      ← ENNReal.ofReal_add (effDist_nonneg θ j M.ha1.le) (by linarith [effDist_le_one θ j M.ha1.le])]
  have hsum : effDist M θ j M.a + (1 - effDist M θ j M.a) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

instance rivalBidMeasure_isProbability (M : Market) (θ : VisitStrategy M) (j : Fin M.m) :
    IsProbabilityMeasure (rivalBidMeasure M θ j) :=
  ⟨rivalBidMeasure_univ M θ j⟩

instance rivalBidProdMeasure_isProbability (M : Market) (θ : VisitStrategy M) (j : Fin M.m) :
    IsProbabilityMeasure (rivalBidProdMeasure M θ j) := by
  unfold rivalBidProdMeasure
  infer_instance

/-- Interim expected winning probability of buyer `i` reporting `v` under uniform random
priority `π ∈ S_n` and i.i.d. rival effective bids drawn from `rivalBidMeasure M θ j`. -/
noncomputable def interimAlloc (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) (i : Fin M.n) (v : ℝ) : ℝ :=
  (1 / (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ)) *
    ∑ π : Equiv.Perm (Fin M.n),
      ∫ b, exPostWin mech (Function.update b i v) π i ∂(rivalBidProdMeasure M θ j)

/-- Interim expected surplus of buyer `i` with type `v` bidding truthfully. -/
noncomputable def interimSurplus (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) (i : Fin M.n) (v : ℝ) : ℝ :=
  (1 / (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ)) *
    ∑ π : Equiv.Perm (Fin M.n),
      ∫ b, (v * exPostWin mech (Function.update b i v) π i -
        exPostPay mech (Function.update b i v) π i) ∂(rivalBidProdMeasure M θ j)

/-- Interim expected payment of buyer `i` reporting `v`. -/
noncomputable def interimPayment (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) (i : Fin M.n) (v : ℝ) : ℝ :=
  (1 / (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ)) *
    ∑ π : Equiv.Perm (Fin M.n),
      ∫ b, exPostPay mech (Function.update b i v) π i ∂(rivalBidProdMeasure M θ j)

/-- Fiber cardinality in `S_n`: for every `i, r : Fin n`, `n * #{π | π i = r} = n!`. -/
private lemma card_perm_fiber {n : ℕ} (i r : Fin n) :
    n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π i = r).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  have heq_card : ∀ r' : Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π i = r').card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π i = r).card := by
    intro r'
    refine Finset.card_bij (fun π _ => π.trans (Equiv.swap r' r)) ?_ ?_ ?_
    · intro π hπ
      have h := (Finset.mem_filter.mp hπ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩
    · intro π₁ _ π₂ _ heq
      exact Equiv.ext fun x =>
        (Equiv.swap r' r).injective (congrArg (fun e : Equiv.Perm (Fin n) => e x) heq)
    · intro π hπ
      have h := (Finset.mem_filter.mp hπ).2
      refine ⟨π.trans (Equiv.swap r' r),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩, ?_⟩
      ext x; simp
  have hsum : ∑ r' : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π i = r').card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun r' : Fin n =>
          Finset.univ.filter fun π : Equiv.Perm (Fin n) => π i = r') = Finset.univ := by
        ext π; simp
      rw [huniv, Finset.card_univ]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      have := ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
      exact hne this
  simp_rw [heq_card] at hsum
  simpa using hsum

private lemma card_perm_lt_and_gt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ((Finset.univ.erase i).filter fun k => π k < π i).card = (π i).val ∧
    ((Finset.univ.erase i).filter fun k => π i < π k).card = n - 1 - (π i).val := by
  have hlt : ((Finset.univ.erase i).filter fun k => π k < π i).card = (π i).val := by
    rw [← Finset.card_range (π i).val]
    refine Finset.card_bij (fun k _ => (π k).val) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ heq
      exact π.injective (Fin.ext heq)
    · intro m hm
      rw [Finset.mem_range] at hm
      let m' : Fin n := ⟨m, lt_trans hm (π i).isLt⟩
      have hne : π.symm m' ≠ i := by
        intro h
        have : m' = π i := (Equiv.symm_apply_eq π).mp h
        have : m = (π i).val := congrArg Fin.val this
        omega
      refine ⟨π.symm m', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩, ?_⟩
      · simp [m']; exact hm
      · simp [m']
  have hgt : ((Finset.univ.erase i).filter fun k => π i < π k).card = n - 1 - (π i).val := by
    have hsplit : ((Finset.univ.erase i).filter fun k => π k < π i).card +
        ((Finset.univ.erase i).filter fun k => ¬ π k < π i).card =
        (Finset.univ.erase i).card :=
      Finset.card_filter_add_card_filter_not _
    have hfilt_eq : ((Finset.univ.erase i).filter fun k => ¬ π k < π i) =
        ((Finset.univ.erase i).filter fun k => π i < π k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hki, hnot⟩
        exact ⟨hki, lt_of_le_of_ne (not_lt.mp hnot) (fun h => hki (π.injective h.symm))⟩
      · rintro ⟨hki, hgt'⟩
        exact ⟨hki, not_lt.mpr hgt'.le⟩
    rw [hfilt_eq, hlt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin] at hsplit
    omega
  exact ⟨hlt, hgt⟩

/-- **Interim Allocation Bridge (Equation (2))**:
Averaging the ex-post winning indicator of the priority-order Vickrey mechanism over uniform
priority permutations `π ∈ S_n` and `n - 1` i.i.d. rival effective bids drawn from
`rivalBidMeasure M θ j` recovers `alloc M mech (effDist M θ j) v` for every `v ∈ [0, 1]`. -/
theorem priorityVickrey_interim_alloc_eq (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) (i : Fin M.n) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    interimAlloc M mech θ j i v = alloc M mech (effDist M θ j) v := by
  let μ := rivalBidMeasure M θ j
  let μP := rivalBidProdMeasure M θ j
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin M.n))
  unfold interimAlloc
  by_cases hvr : v < mech.r
  · -- Case 1: `v < mech.r`
    rw [alloc_below_r M mech _ hvr]
    have h0 : ∀ π : Equiv.Perm (Fin M.n),
        ∫ b, exPostWin mech (Function.update b i v) π i ∂(rivalBidProdMeasure M θ j) = 0 := by
      intro π
      have hfun : ∀ b, exPostWin mech (Function.update b i v) π i = 0 := by
        intro b; unfold exPostWin
        have hnot : ¬ priorityWins mech (Function.update b i v) π i := fun h => by
          have := h.1; rw [Function.update_self] at this; linarith
        simp [hnot]
      simp [hfun]
    simp [h0]
  · push Not at hvr
    by_cases hpool : ∃ I ∈ mech.pools, I.α < v ∧ v < I.β
    · -- Case 2: `v` lies strictly inside a pool `I = (α, β)`
      obtain ⟨I, hI, hv1, hv2⟩ := hpool
      rw [alloc_in_pool M mech _ hI ⟨hv1, hv2⟩]
      have hIα0 : 0 ≤ I.α := mech.hr0.trans (mech.hpools_in I hI).1
      have hIβ1 : I.β ≤ 1 := (mech.hpools_in I hI).2
      have hIα1 : I.α ≤ 1 := I.hαβ.le.trans hIβ1
      have hIβ0 : 0 ≤ I.β := hIα0.trans I.hαβ.le
      -- For each fixed `π`, the winning event is an exact product box!
      have hint_pi : ∀ π : Equiv.Perm (Fin M.n),
          ∫ b, exPostWin mech (Function.update b i v) π i ∂(rivalBidProdMeasure M θ j) =
            (effDist M θ j I.β) ^ (π i).val * (effDist M θ j I.α) ^ (M.n - 1 - (π i).val) := by
        intro π
        let S : Fin M.n → Set ℝ := fun k =>
          if k = i then Set.univ
          else if π k < π i then Iio I.β
          else Iic I.α
        have hS_meas : ∀ k, MeasurableSet (S k) := fun k => by
          dsimp only [S]; split_ifs
          · exact MeasurableSet.univ
          · exact measurableSet_Iio
          · exact measurableSet_Iic
        have hbox_eq : ∀ b : Fin M.n → ℝ,
            priorityWins mech (Function.update b i v) π i ↔ b ∈ Set.univ.pi S := by
          intro b
          simp only [priorityWins, Function.update_self, Set.mem_pi, Set.mem_univ, true_imp_iff]
          constructor
          · intro h k
            by_cases hki : k = i
            · simp [S, hki]
            · simp only [S, hki, ↓reduceIte]
              have hbeat := h.2 k hki
              rw [Function.update_of_ne hki] at hbeat
              split_ifs with hπ
              · rcases hbeat with hkr | hlt | ⟨heq, _⟩
                · exact lt_of_lt_of_le hkr ((mech.hpools_in I hI).1.trans I.hαβ.le)
                · exact (ironedBid_le_in_pool_iff mech hI ⟨hv1, hv2⟩ (b k)).mp hlt.le
                · exact (ironedBid_le_in_pool_iff mech hI ⟨hv1, hv2⟩ (b k)).mp heq.le
              · have hπ' : π i < π k :=
                  lt_of_le_of_ne (not_lt.mp hπ) (fun h => hki (π.injective h.symm))
                rcases hbeat with hkr | hlt | ⟨_, hπbad⟩
                · exact hkr.le.trans (mech.hpools_in I hI).1
                · exact (ironedBid_lt_in_pool_iff mech hI ⟨hv1, hv2⟩ (b k)).mp hlt
                · exact absurd (lt_trans hπ' hπbad) (lt_irrefl _)
          · intro hmem
            refine ⟨hvr, fun k hki => ?_⟩
            rw [Function.update_of_ne hki]
            have hk := hmem k
            simp only [S, hki, ↓reduceIte] at hk
            split_ifs at hk with hπ
            · have hle := (ironedBid_le_in_pool_iff mech hI ⟨hv1, hv2⟩ (b k)).mpr hk
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact Or.inr (Or.inl hlt)
              · exact Or.inr (Or.inr ⟨heq, hπ⟩)
            · exact Or.inr (Or.inl ((ironedBid_lt_in_pool_iff mech hI ⟨hv1, hv2⟩ (b k)).mpr hk))
        have hind : (fun b => exPostWin mech (Function.update b i v) π i) =
            (Set.univ.pi S).indicator (1 : (Fin M.n → ℝ) → ℝ) := by
          ext b; unfold exPostWin Set.indicator
          by_cases h : b ∈ Set.univ.pi S
          · simp [h, (hbox_eq b).mpr h]
          · simp [h, mt (hbox_eq b).mp h]
        rw [hind]
        change ∫ b, (Set.univ.pi S).indicator 1 b ∂μP = _
        rw [integral_indicator_one (MeasurableSet.univ_pi hS_meas)]
        change (μP (Set.univ.pi S)).toReal = _
        rw [show μP = Measure.pi (fun _ : Fin M.n => μ) from rfl, Measure.pi_pi]
        have hprod : ∏ k : Fin M.n, μ (S k) =
            ENNReal.ofReal ((effDist M θ j I.β) ^ (π i).val *
              (effDist M θ j I.α) ^ (M.n - 1 - (π i).val)) := by
          have hval : ∀ k : Fin M.n, μ (S k) =
              if k = i then 1
              else if π k < π i then ENNReal.ofReal (effDist M θ j I.β)
              else ENNReal.ofReal (effDist M θ j I.α) := by
            intro k; dsimp only [S]
            split_ifs with h1 h2
            · exact rivalBidMeasure_univ M θ j
            · exact rivalBidMeasure_apply_Iio M θ j hIβ0 hIβ1
            · exact rivalBidMeasure_apply_Iic M θ j hIα0 hIα1
          simp_rw [hval]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, one_mul]
          have hno_i : ∀ k ∈ Finset.univ.erase i,
              (if k = i then (1 : ENNReal)
               else if π k < π i then ENNReal.ofReal (effDist M θ j I.β)
               else ENNReal.ofReal (effDist M θ j I.α)) =
              if π k < π i then ENNReal.ofReal (effDist M θ j I.β)
              else ENNReal.ofReal (effDist M θ j I.α) := by
            intro k hk; simp [(Finset.mem_erase.mp hk).1]
          rw [Finset.prod_congr rfl hno_i, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have hcards := card_perm_lt_and_gt π i
          have hfilt_eq : (Finset.univ.erase i).filter (fun k => ¬ π k < π i) =
              (Finset.univ.erase i).filter (fun k => π i < π k) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun ⟨hki, hnot⟩ => ⟨hki, lt_of_le_of_ne (not_lt.mp hnot) (fun h => hki (π.injective h.symm))⟩,
              fun ⟨hki, hgt⟩ => ⟨hki, not_lt.mpr hgt.le⟩⟩
          rw [hfilt_eq, hcards.1, hcards.2,
              ← ENNReal.ofReal_pow (effDist_nonneg θ j hIβ1),
              ← ENNReal.ofReal_pow (effDist_nonneg θ j hIα1),
              ← ENNReal.ofReal_mul (pow_nonneg (effDist_nonneg θ j hIβ1) _)]
        rw [hprod, ENNReal.toReal_ofReal
          (mul_nonneg (pow_nonneg (effDist_nonneg θ j hIβ1) _) (pow_nonneg (effDist_nonneg θ j hIα1) _))]
      simp_rw [hint_pi]
      -- Group the sum over `π ∈ S_n` by the rank `r = π i ∈ Fin M.n`!
      have hgroup : ∑ π : Equiv.Perm (Fin M.n),
            (effDist M θ j I.β) ^ (π i).val * (effDist M θ j I.α) ^ (M.n - 1 - (π i).val) =
          ∑ r : Fin M.n,
            ((Finset.univ.filter fun π : Equiv.Perm (Fin M.n) => π i = r).card : ℝ) *
              ((effDist M θ j I.β) ^ r.val * (effDist M θ j I.α) ^ (M.n - 1 - r.val)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin M.n) => π i)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hcongr : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin M.n) => π i = r),
            (effDist M θ j I.β) ^ (π i).val * (effDist M θ j I.α) ^ (M.n - 1 - (π i).val) =
            (effDist M θ j I.β) ^ r.val * (effDist M θ j I.α) ^ (M.n - 1 - r.val) := by
          intro π hπ; rw [(Finset.mem_filter.mp hπ).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hgroup, poolAvg_eq_sum M.n (by have := M.hn; omega)]
      have hfiber_real : ∀ r : Fin M.n,
          ((Finset.univ.filter fun π : Equiv.Perm (Fin M.n) => π i = r).card : ℝ) =
            (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ) / (M.n : ℝ) := by
        intro r
        have hnat := card_perm_fiber i r
        have hreal : (M.n : ℝ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin M.n) => π i = r).card : ℝ) =
            (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ) := by exact_mod_cast hnat
        rw [eq_div_iff M.n_pos_real.ne', mul_comm]; exact hreal
      simp_rw [hfiber_real, ← Finset.mul_sum]
      have hcancel : (1 / (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ)) *
          ((Fintype.card (Equiv.Perm (Fin M.n)) : ℝ) / (M.n : ℝ) *
            ∑ r : Fin M.n, (effDist M θ j I.β) ^ r.val * (effDist M θ j I.α) ^ (M.n - 1 - r.val)) =
          (∑ r : Fin M.n, (effDist M θ j I.β) ^ r.val * (effDist M θ j I.α) ^ (M.n - 1 - r.val)) / (M.n : ℝ) := by
        field_simp [hcard_pos.ne', M.n_pos_real.ne']
      rw [hcancel]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k => (effDist M θ j I.β) ^ k * (effDist M θ j I.α) ^ (M.n - 1 - k)) M.n,
          ← Finset.sum_range_reflect (fun k => (effDist M θ j I.α) ^ k * (effDist M θ j I.β) ^ (M.n - 1 - k)) M.n]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hsub : M.n - 1 - (M.n - 1 - k) = k := by omega
      rw [hsub, mul_comm]
    · -- Case 3: `v ≥ mech.r` and `v` is outside all pools
      push Not at hpool
      have hoff : ∀ I ∈ mech.pools, ¬ (I.α < v ∧ v < I.β) :=
        fun I hI h => not_le.mpr h.2 (hpool I hI h.1)
      rw [alloc_off_pools M mech _ hvr hoff]
      -- For every `π`, winning agrees a.e. with the product box `∀ k ≠ i, b k < v`!
      have hint_pi : ∀ π : Equiv.Perm (Fin M.n),
          ∫ b, exPostWin mech (Function.update b i v) π i ∂(rivalBidProdMeasure M θ j) =
            (effDist M θ j v) ^ (M.n - 1) := by
        intro π
        let S : Fin M.n → Set ℝ := fun k => if k = i then Set.univ else Iio v
        have hS_meas : ∀ k, MeasurableSet (S k) := fun k => by
          dsimp only [S]; split_ifs
          · exact MeasurableSet.univ
          · exact measurableSet_Iio
        have hae_notie : ∀ᵐ b ∂μP, ∀ k : Fin M.n, k ≠ i → b k ≠ v := by
          rw [ae_all_iff]
          intro k
          by_cases hki : k = i
          · exact Eventually.of_forall fun _ h => absurd hki h
          · have hnull : μP {b : Fin M.n → ℝ | b k = v} = 0 := by
              have hbox : {b : Fin M.n → ℝ | b k = v} =
                  Set.univ.pi (fun l => if l = k then {v} else Set.univ) := by
                ext b; simp [Set.mem_pi]
              rw [hbox, show μP = Measure.pi (fun _ : Fin M.n => μ) from rfl, Measure.pi_pi]
              refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
              simp only [↓reduceIte]
              exact rivalBidMeasure_singleton M θ j hv.1
            have hae_k : ∀ᵐ b ∂μP, b k ≠ v := by
              rw [ae_iff]; simpa using hnull
            filter_upwards [hae_k] with b hb _
            exact hb
        have hae_eq : (fun b => exPostWin mech (Function.update b i v) π i) =ᵐ[μP]
            (Set.univ.pi S).indicator (1 : (Fin M.n → ℝ) → ℝ) := by
          filter_upwards [hae_notie] with b hb
          have hiff : priorityWins mech (Function.update b i v) π i ↔ b ∈ Set.univ.pi S := by
            simp only [priorityWins, Function.update_self, Set.mem_pi, Set.mem_univ, true_imp_iff]
            constructor
            · intro h k
              by_cases hki : k = i
              · simp [S, hki]
              · simp only [S, hki, ↓reduceIte, mem_Iio]
                have hbeat := h.2 k hki
                rw [Function.update_of_ne hki] at hbeat
                rcases hbeat with hkr | hlt | ⟨heq, _⟩
                · exact lt_of_lt_of_le hkr hvr
                · exact (ironedBid_lt_off_pools_iff mech hoff (b k)).mp hlt
                · exfalso
                  have hlt_or_gt : b k < v ∨ v < b k := lt_or_gt_of_ne (hb k hki)
                  rcases hlt_or_gt with h1 | h1
                  · have := (ironedBid_lt_off_pools_iff mech hoff (b k)).mpr h1; linarith
                  · have := (ironedBid_gt_off_pools_iff mech hoff (b k)).mpr h1; linarith
            · intro hmem
              refine ⟨hvr, fun k hki => ?_⟩
              rw [Function.update_of_ne hki]
              have hk : b k < v := by simpa [S, hki] using hmem k
              exact Or.inr (Or.inl ((ironedBid_lt_off_pools_iff mech hoff (b k)).mpr hk))
          unfold exPostWin Set.indicator
          by_cases h : b ∈ Set.univ.pi S
          · simp [h, hiff.mpr h]
          · simp [h, mt hiff.mp h]
        change ∫ b, exPostWin mech (Function.update b i v) π i ∂μP = _
        rw [integral_congr_ae hae_eq, integral_indicator_one (MeasurableSet.univ_pi hS_meas)]
        change (μP (Set.univ.pi S)).toReal = _
        rw [show μP = Measure.pi (fun _ : Fin M.n => μ) from rfl, Measure.pi_pi]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hμu : μ Set.univ = 1 := rivalBidMeasure_univ M θ j
        simp only [S, ↓reduceIte, hμu, one_mul]
        have hno_i : ∀ k ∈ Finset.univ.erase i,
            μ (if k = i then Set.univ else Iio v) = ENNReal.ofReal (effDist M θ j v) := by
          intro k hk
          simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte]
          exact rivalBidMeasure_apply_Iio M θ j hv.1 hv.2
        rw [Finset.prod_congr rfl hno_i, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (effDist_nonneg θ j hv.2),
            ENNReal.toReal_ofReal (pow_nonneg (effDist_nonneg θ j hv.2) _)]
      simp_rw [hint_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']

/-- Joint measurability of `(u, b) ↦ exPostWin mech (Function.update b i u) π i` on `ℝ × (Fin n → ℝ)`. -/
private lemma exPostWin_update_measurable {n : ℕ} (mech : HierarchicalMech)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Measurable (fun p : ℝ × (Fin n → ℝ) =>
      exPostWin mech (Function.update p.2 i p.1) π i) := by
  have hset : MeasurableSet {p : ℝ × (Fin n → ℝ) |
      priorityWins mech (Function.update p.2 i p.1) π i} := by
    have heq : {p : ℝ × (Fin n → ℝ) | priorityWins mech (Function.update p.2 i p.1) π i} =
        {p : ℝ × (Fin n → ℝ) | mech.r ≤ p.1} ∩
        ⋂ j ∈ (Finset.univ.erase i : Set (Fin n)),
          ({p : ℝ × (Fin n → ℝ) | p.2 j < mech.r} ∪
           {p : ℝ × (Fin n → ℝ) | ironedBid mech (p.2 j) < ironedBid mech p.1} ∪
           ({p : ℝ × (Fin n → ℝ) | ironedBid mech (p.2 j) = ironedBid mech p.1} ∩
            {p : ℝ × (Fin n → ℝ) | π j < π i})) := by
      ext ⟨u, b⟩
      simp only [mem_ofPred_eq, priorityWins, Function.update_self, mem_inter_iff, mem_iInter,
        Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, mem_union]
      constructor
      · rintro ⟨hr, hall⟩
        refine ⟨hr, fun j hji => ?_⟩
        have h := hall j hji
        rw [Function.update_of_ne hji] at h
        rcases h with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      · rintro ⟨hr, hall⟩
        refine ⟨hr, fun j hji => ?_⟩
        rw [Function.update_of_ne hji]
        rcases hall j hji with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
    rw [heq]
    have h_u : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1) := measurable_fst
    have h_bj : ∀ j : Fin n, Measurable (fun p : ℝ × (Fin n → ℝ) => p.2 j) := fun j =>
      (measurable_pi_apply j).comp measurable_snd
    refine (measurableSet_le measurable_const h_u).inter ?_
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have h1 := measurableSet_lt (h_bj j) (measurable_const (a := mech.r))
    have h2 := measurableSet_lt ((ironedBid_measurable mech).comp (h_bj j))
      ((ironedBid_measurable mech).comp h_u)
    have h3 := measurableSet_eq_fun ((ironedBid_measurable mech).comp (h_bj j))
      ((ironedBid_measurable mech).comp h_u)
    have h4 : MeasurableSet {p : ℝ × (Fin n → ℝ) | π j < π i} := MeasurableSet.const _
    exact (h1.union h2).union (h3.inter h4)
  unfold exPostWin
  exact Measurable.ite hset measurable_const measurable_const

/-- **Interim Surplus Bridge (Equation (3))**:
For every `v ∈ [0, 1]`, buyer `i`'s interim expected truthful surplus in the priority-order
Vickrey mechanism equals `surplus M mech (effDist M θ j) v = ∫_0^v alloc M mech (effDist M θ j) u du`. -/
theorem priorityVickrey_interim_surplus_eq (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) (i : Fin M.n) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    interimSurplus M mech θ j i v = surplus M mech (effDist M θ j) v := by
  let μP := rivalBidProdMeasure M θ j
  have hswap_pi : ∀ π : Equiv.Perm (Fin M.n),
      ∫ b, (v * exPostWin mech (Function.update b i v) π i -
          exPostPay mech (Function.update b i v) π i) ∂μP =
        ∫ u in (0 : ℝ)..v, (∫ b, exPostWin mech (Function.update b i u) π i ∂μP) := by
    intro π
    simp_rw [priorityVickrey_exPost_envelope mech _ π i hv.1,
        intervalIntegral.integral_of_le hv.1]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) v)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    have hint_prod : Integrable (fun p : ℝ × (Fin M.n → ℝ) =>
        exPostWin mech (Function.update p.2 i p.1) π i)
        ((volume.restrict (Ioc 0 v)).prod μP) := by
      refine Integrable.of_bound (exPostWin_update_measurable mech π i).aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun p => by
        rcases priorityVickrey_exPostWin_mem mech (Function.update p.2 i p.1) π i with h | h <;>
          simp [h]
    exact (MeasureTheory.integral_integral_swap hint_prod).symm
  unfold interimSurplus
  change (1 / (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ)) *
    ∑ π : Equiv.Perm (Fin M.n),
      ∫ b, (v * exPostWin mech (Function.update b i v) π i -
        exPostPay mech (Function.update b i v) π i) ∂μP = _
  simp_rw [hswap_pi]
  have hint_u : ∀ π : Equiv.Perm (Fin M.n),
      IntervalIntegrable (fun u => ∫ b, exPostWin mech (Function.update b i u) π i ∂μP) volume 0 v := by
    intro π
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) v)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    have hint_prod : Integrable (fun p : ℝ × (Fin M.n → ℝ) =>
        exPostWin mech (Function.update p.2 i p.1) π i)
        ((volume.restrict (Ioc 0 v)).prod μP) := by
      refine Integrable.of_bound (exPostWin_update_measurable mech π i).aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun p => by
        rcases priorityVickrey_exPostWin_mem mech (Function.update p.2 i p.1) π i with h | h <;>
          simp [h]
    exact ⟨hint_prod.integral_prod_left, by rw [Ioc_eq_empty (not_lt.mpr hv.1)]; exact integrableOn_empty⟩
  rw [← intervalIntegral.integral_finsetSum (fun π _ => hint_u π),
      ← intervalIntegral.integral_const_mul]
  unfold surplus
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hv.1] at hu
  exact priorityVickrey_interim_alloc_eq M mech θ j i ⟨hu.1, hu.2.trans hv.2⟩

/-- **Interim Payment Bridge (Equation (3))**:
For every `v ∈ [0, 1]`, buyer `i`'s interim expected Vickrey payment equals
`payment M mech (effDist M θ j) v = v * alloc M mech (effDist M θ j) v - surplus M mech (effDist M θ j) v`. -/
theorem priorityVickrey_interim_payment_eq (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) (i : Fin M.n) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    interimPayment M mech θ j i v = payment M mech (effDist M θ j) v := by
  let μP := rivalBidProdMeasure M θ j
  have hrel : interimSurplus M mech θ j i v =
      v * interimAlloc M mech θ j i v - interimPayment M mech θ j i v := by
    unfold interimSurplus interimAlloc interimPayment
    have hint_w : ∀ π : Equiv.Perm (Fin M.n),
        Integrable (fun b => v * exPostWin mech (Function.update b i v) π i) μP := by
      intro π
      have hmeas : Measurable (fun b : Fin M.n → ℝ => exPostWin mech (Function.update b i v) π i) :=
        (exPostWin_update_measurable mech π i).comp (measurable_const.prodMk measurable_id)
      refine (Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun b => ?_)).const_mul v
      rcases priorityVickrey_exPostWin_mem mech (Function.update b i v) π i with h | h <;> simp [h]
    have hint_s : ∀ π : Equiv.Perm (Fin M.n),
        Integrable (fun b => v * exPostWin mech (Function.update b i v) π i -
          exPostPay mech (Function.update b i v) π i) μP := by
      intro π
      simp_rw [priorityVickrey_exPost_envelope mech _ π i hv.1, intervalIntegral.integral_of_le hv.1]
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) v)) :=
        ⟨by simp [Real.volume_Ioc]⟩
      have hint_prod : Integrable (fun p : ℝ × (Fin M.n → ℝ) =>
          exPostWin mech (Function.update p.2 i p.1) π i)
          ((volume.restrict (Ioc 0 v)).prod μP) := by
        refine Integrable.of_bound (exPostWin_update_measurable mech π i).aestronglyMeasurable 1 ?_
        exact Eventually.of_forall fun p => by
          rcases priorityVickrey_exPostWin_mem mech (Function.update p.2 i p.1) π i with h | h <;>
            simp [h]
      exact hint_prod.integral_prod_right
    have hint_p : ∀ π : Equiv.Perm (Fin M.n),
        Integrable (fun b => exPostPay mech (Function.update b i v) π i) μP := by
      intro π
      have hsub : (fun b => exPostPay mech (Function.update b i v) π i) =
          (fun b => v * exPostWin mech (Function.update b i v) π i -
            (v * exPostWin mech (Function.update b i v) π i -
              exPostPay mech (Function.update b i v) π i)) := by ext b; ring
      rw [hsub]
      exact (hint_w π).sub (hint_s π)
    have hsplit : ∀ π : Equiv.Perm (Fin M.n),
        ∫ b, (v * exPostWin mech (Function.update b i v) π i -
            exPostPay mech (Function.update b i v) π i) ∂μP =
          v * (∫ b, exPostWin mech (Function.update b i v) π i ∂μP) -
            ∫ b, exPostPay mech (Function.update b i v) π i ∂μP := by
      intro π
      rw [integral_sub (hint_w π) (hint_p π), integral_const_mul]
    change (1 / (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin M.n),
          ∫ b, (v * exPostWin mech (Function.update b i v) π i -
            exPostPay mech (Function.update b i v) π i) ∂μP =
      v * ((1 / (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin M.n),
          ∫ b, exPostWin mech (Function.update b i v) π i ∂μP) -
      (1 / (Fintype.card (Equiv.Perm (Fin M.n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin M.n),
          ∫ b, exPostPay mech (Function.update b i v) π i ∂μP
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  unfold payment
  rw [← priorityVickrey_interim_alloc_eq M mech θ j i hv,
      ← priorityVickrey_interim_surplus_eq M mech θ j i hv]
  linarith

end PriorityOrderVickrey

end AuctionCompetition
