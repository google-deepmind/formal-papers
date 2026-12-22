module

public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import PaperLib.MeasureTheory.Geometric.SymbolicFrostman

/-!
# Weighted Subshift Pressure and the Bowen--Barreira Hausdorff Dimension Formula

This module develops weighted prefix partition sums, subadditive weighted subshift pressure, and
the Bowen--Barreira Hausdorff dimension formula under standard Lean axioms for one-sided subshifts
`X ⊆ ℕ → A` over a finite alphabet `A` equipped with inhomogeneous contraction weights `r : A → ℝ`,
together with bi-Lipschitz coding transfer into arbitrary metric spaces, the full-shift
Moran--Hutchinson equation, and concrete positive and zero dimension witnesses on `ℕ → Bool`.

## Main declarations

* `SymbolicDynamics.FullShift.weightedPrefixSum`: weighted prefix partition sum
  `Z_X(r, s, n) = ∑_{w ∈ P_n(X)} (wordWeight r w)^s` and submultiplicativity.
* `SymbolicDynamics.FullShift.weightedSubshiftPressure`: weighted subshift pressure
  `P_X(r, s) = inf_{n ≥ 1} (log Z_X(r, s, n) / n)` (and `0` on `∅`), Fekete limit, cover-entropy
  specialization, Lipschitz regularity, strict antitonicity, and coercivity.
* `SymbolicDynamics.FullShift.weightedSubshiftDim`: Bowen--Barreira root
  `s_X(r) = inf {s ≥ 0 | P_X(r, s) ≤ 0}`, unique pressure zero, and zero-entropy characterization.
* `SymbolicDynamics.FullShift.dimH_weightedSym_eq_weightedSubshiftDim`,
  `SymbolicDynamics.FullShift.Subshift.dimH_weightedSym_eq`, and
  `SymbolicDynamics.FullShift.dimH_image_eq_weightedSubshiftDim_of_biLipschitz`: exact Hausdorff
  dimension formula in `PiNat.weightedSymMetricSpace r hr0 hr1`, bi-Lipschitz transfer, full-shift
  Moran--Hutchinson formulas, and binary witnesses.

## References

* Jian Lu, Wolfgang Steiner, Yuru Zou, *Hausdorff dimension of double base expansions and binary
  shifts with a hole*, arXiv:2509.04227 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SymbolicDynamics.FullShift

/-! ### 1. Weighted prefix partition sum `weightedPrefixSum` -/

section WeightedPrefixSum

private lemma wordWeight_ofFn_rpow_eq_prod {A : Type*} {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a)
    (s : ℝ) {n : ℕ} (w : Fin n → A) :
    PiNat.wordWeight r (List.ofFn w) ^ s = ∏ i : Fin n, r (w i) ^ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, PiNat.wordWeight_cons,
      Real.mul_rpow (hr0 _) (PiNat.wordWeight_nonneg hr0 _), Fin.prod_univ_succ, ih]

private lemma sum_pi_prod_eq_pow {B : Type*} [Fintype B] (g : B → ℝ) (n : ℕ) :
    (∑ w : Fin n → B, ∏ i : Fin n, g (w i)) = (∑ b : B, g b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ B)).sum_comp]
    simp_rw [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, ih, pow_succ']

variable {A : Type*} [Fintype A]

/-- **Weighted prefix partition sum** of a configuration set `X ⊆ ℕ → A` at real exponent `s` and
length `n`: the sum of `(PiNat.wordWeight r (List.ofFn w)) ^ s` over `w ∈ prefixBlocks X n`. -/
@[expose]
def weightedPrefixSum (r : A → ℝ) (X : Set (ℕ → A)) (s : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (· ∈ prefixBlocks X n), PiNat.wordWeight r (List.ofFn w) ^ s

/-- Definitional expansion of `weightedPrefixSum`. -/
theorem weightedPrefixSum_def (r : A → ℝ) (X : Set (ℕ → A)) (s : ℝ) (n : ℕ) :
    weightedPrefixSum r X s n = by
      classical
      exact ∑ w ∈ Finset.univ.filter (· ∈ prefixBlocks X n),
        PiNat.wordWeight r (List.ofFn w) ^ s := rfl

private lemma weightedPrefixSum_eq_sum_subtype (r : A → ℝ) (X : Set (ℕ → A)) (s : ℝ) (n : ℕ) :
    weightedPrefixSum r X s n = by
      classical
      exact ∑ w : prefixBlocks X n, PiNat.wordWeight r (List.ofFn w.val) ^ s := by
  classical
  rw [weightedPrefixSum_def]
  exact Finset.sum_subtype (Finset.univ.filter (· ∈ prefixBlocks X n)) (fun _ ↦ by simp)
    (fun w ↦ PiNat.wordWeight r (List.ofFn w) ^ s)

/-- The weighted prefix partition sum of the empty configuration set is `0`. -/
@[simp, grind =]
theorem weightedPrefixSum_empty (r : A → ℝ) (s : ℝ) (n : ℕ) :
    weightedPrefixSum r (∅ : Set (ℕ → A)) s n = 0 := by
  classical simp [weightedPrefixSum_def]

/-- At length `0`, any nonempty configuration set has weighted prefix partition sum `1`. -/
@[simp]
theorem weightedPrefixSum_zero {r : A → ℝ} {X : Set (ℕ → A)} (hX : X.Nonempty) (s : ℝ) :
    weightedPrefixSum r X s 0 = 1 := by
  classical
  have ⟨x, hx⟩ := hX
  have hflt : Finset.univ.filter (· ∈ prefixBlocks X 0) = (Finset.univ : Finset (Fin 0 → A)) :=
    Finset.filter_true_of_mem fun w _ ↦ mem_prefixBlocks_iff.mpr ⟨x, hx, funext fun i ↦ Fin.elim0 i⟩
  rw [weightedPrefixSum_def, hflt, Finset.univ_unique]
  simp

/-- At exponent `s = 0`, `weightedPrefixSum r X 0 n` recovers `(wordComplexity X n : ℝ)`. -/
@[simp, grind =]
theorem weightedPrefixSum_zero_exp (r : A → ℝ) (X : Set (ℕ → A)) (n : ℕ) :
    weightedPrefixSum r X 0 n = (wordComplexity X n : ℝ) := by
  classical
  rw [weightedPrefixSum_eq_sum_subtype]
  simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [wordComplexity_def, Nat.card_eq_fintype_card]

/-- Over a discrete alphabet, taking the topological closure of `X` preserves `weightedPrefixSum`.
-/
@[simp]
theorem weightedPrefixSum_closure [TopologicalSpace A] [DiscreteTopology A] (r : A → ℝ)
    (X : Set (ℕ → A)) (s : ℝ) (n : ℕ) :
    weightedPrefixSum r (closure X) s n = weightedPrefixSum r X s n := by
  classical simp [weightedPrefixSum_def]

/-- On the full shift `Set.univ : Set (ℕ → A)` over a nonempty finite alphabet with nonnegative
weights, `weightedPrefixSum r Set.univ s n = (∑ a : A, r a ^ s) ^ n`. -/
@[simp]
theorem weightedPrefixSum_univ [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (s : ℝ) (n : ℕ) :
    weightedPrefixSum r (Set.univ : Set (ℕ → A)) s n = (∑ a : A, r a ^ s) ^ n := by
  classical
  have hflt : Finset.univ.filter (· ∈ prefixBlocks (Set.univ : Set (ℕ → A)) n) = Finset.univ :=
    Finset.filter_true_of_mem fun w _ ↦ by simp [prefixBlocks_univ]
  rw [weightedPrefixSum_def, hflt]
  simp_rw [wordWeight_ofFn_rpow_eq_prod hr0 s]
  exact sum_pi_prod_eq_pow (fun a ↦ r a ^ s) n

/-- For nonnegative weights `0 ≤ r a`, `weightedPrefixSum r X s n` is nonnegative. -/
theorem weightedPrefixSum_nonneg {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (X : Set (ℕ → A)) (s : ℝ)
    (n : ℕ) : 0 ≤ weightedPrefixSum r X s n := by
  classical
  rw [weightedPrefixSum_def]
  exact Finset.sum_nonneg fun w _ ↦ Real.rpow_nonneg (PiNat.wordWeight_nonneg hr0 _) s

/-- For strictly positive weights `0 < r a` and nonempty `X`, `0 < weightedPrefixSum r X s n`. -/
theorem weightedPrefixSum_pos {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {X : Set (ℕ → A)}
    (hX : X.Nonempty) (s : ℝ) (n : ℕ) : 0 < weightedPrefixSum r X s n := by
  classical
  have ⟨x, hx⟩ := hX
  rw [weightedPrefixSum_def]
  refine Finset.sum_pos (fun w _ ↦ Real.rpow_pos_of_pos (PiNat.wordWeight_pos hr0 _) s) ?_
  exact ⟨fun i ↦ x i.val, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, mem_prefixBlocks_iff.mpr ⟨x, hx, rfl⟩⟩⟩

/-- For strictly positive weights `0 < r a`, `weightedPrefixSum r X s n = 0` iff `X = ∅`. -/
@[simp]
theorem weightedPrefixSum_eq_zero_iff {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {X : Set (ℕ → A)}
    {s : ℝ} {n : ℕ} : weightedPrefixSum r X s n = 0 ↔ X = ∅ := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · exact ⟨fun h ↦ absurd h (weightedPrefixSum_pos hr0 hX s n).ne', fun h ↦ absurd h hX.ne_empty⟩

/-- Subset monotonicity of `weightedPrefixSum` for nonnegative weights. -/
theorem weightedPrefixSum_mono_set {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) {X Y : Set (ℕ → A)}
    (hXY : X ⊆ Y) (s : ℝ) (n : ℕ) :
    weightedPrefixSum r X s n ≤ weightedPrefixSum r Y s n := by
  classical
  rw [weightedPrefixSum_def, weightedPrefixSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
    (fun w _ _ ↦ Real.rpow_nonneg (PiNat.wordWeight_nonneg hr0 _) s)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, prefixBlocks_mono hXY n (Finset.mem_filter.mp hw).2⟩

/-- Exponent antitonicity of `weightedPrefixSum` when `0 < r a ≤ 1`: if `s ≤ t`, then
`weightedPrefixSum r X t n ≤ weightedPrefixSum r X s n`. -/
theorem weightedPrefixSum_anti_exp {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a ≤ 1)
    (X : Set (ℕ → A)) {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    weightedPrefixSum r X t n ≤ weightedPrefixSum r X s n := by
  classical
  rw [weightedPrefixSum_def, weightedPrefixSum_def]
  exact Finset.sum_le_sum fun w _ ↦ Real.rpow_le_rpow_of_exponent_ge (PiNat.wordWeight_pos hr0 _)
    (PiNat.wordWeight_le_one (fun a ↦ (hr0 a).le) hr1 _) hst

/-- Upper step bound:
`weightedPrefixSum r X s (n + 1) ≤ (∑ a : A, r a ^ s) * weightedPrefixSum r X s n`. -/
theorem weightedPrefixSum_succ_le_sum_mul {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) (X : Set (ℕ → A))
    (s : ℝ) (n : ℕ) :
    weightedPrefixSum r X s (n + 1) ≤ (∑ a : A, r a ^ s) * weightedPrefixSum r X s n := by
  classical
  let Sₙ := Finset.univ.filter (· ∈ prefixBlocks X n)
  let Sₙ₁ := Finset.univ.filter (· ∈ prefixBlocks X (n + 1))
  let emb : (Fin n → A) × A → (Fin (n + 1) → A) := fun p ↦ Fin.snoc p.1 p.2
  have hinj : Function.Injective emb := fun p₁ p₂ h ↦
    Prod.ext (funext fun i ↦ by simpa [emb] using congrFun h i.castSucc)
      (by simpa [emb] using congrFun h (Fin.last n))
  have hsub : Sₙ₁ ⊆ (Sₙ ×ˢ (Finset.univ : Finset A)).image emb := fun u hu ↦ by
    rcases mem_prefixBlocks_iff.mp (Finset.mem_filter.mp hu).2 with ⟨x, hx, rfl⟩
    refine Finset.mem_image.mpr ⟨(fun i ↦ x i.val, x n), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_prefixBlocks_iff.mpr ⟨x, hx, rfl⟩⟩,
        Finset.mem_univ _⟩, ?_⟩
    ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;> simp [emb]
  rw [weightedPrefixSum_def, weightedPrefixSum_def]
  calc
    (∑ u ∈ Sₙ₁, PiNat.wordWeight r (List.ofFn u) ^ s)
        ≤ ∑ u ∈ (Sₙ ×ˢ (Finset.univ : Finset A)).image emb,
            PiNat.wordWeight r (List.ofFn u) ^ s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ ↦ Real.rpow_nonneg (PiNat.wordWeight_nonneg hr0 _) s
    _ = ∑ p ∈ Sₙ ×ˢ (Finset.univ : Finset A),
          PiNat.wordWeight r (List.ofFn p.1) ^ s * r p.2 ^ s := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [wordWeight_ofFn_rpow_eq_prod hr0, wordWeight_ofFn_rpow_eq_prod hr0,
        Fin.prod_univ_castSucc]; simp [emb]
    _ = (∑ a : A, r a ^ s) * ∑ w ∈ Sₙ, PiNat.wordWeight r (List.ofFn w) ^ s := by
      rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, mul_comm]

/-- Lower step bound: for `[Nonempty A]`, `0 < r a`, and `0 ≤ s`,
`r_min ^ s * weightedPrefixSum r X s n ≤ weightedPrefixSum r X s (n + 1)`. -/
theorem rpow_inf_mul_weightedPrefixSum_le_succ [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (X : Set (ℕ → A)) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (Finset.univ.inf' Finset.univ_nonempty r) ^ s * weightedPrefixSum r X s n ≤
      weightedPrefixSum r X s (n + 1) := by
  classical
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 ≤ rmin := le_of_lt ((Finset.lt_inf'_iff _).mpr fun a _ ↦ hr0 a)
  let Sₙ := Finset.univ.filter (· ∈ prefixBlocks X n)
  let Sₙ₁ := Finset.univ.filter (· ∈ prefixBlocks X (n + 1))
  choose xw hxw using fun w : Sₙ ↦ mem_prefixBlocks_iff.mp (Finset.mem_filter.mp w.property).2
  let extW : Sₙ → Fin (n + 1) → A := fun w j ↦ xw w j.val
  have hext_mem : ∀ w : Sₙ, extW w ∈ Sₙ₁ := fun w ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_prefixBlocks_iff.mpr ⟨xw w, (hxw w).1, rfl⟩⟩
  have hext_inj : Function.Injective extW := fun w₁ w₂ h ↦ Subtype.ext <| by
    rw [← (hxw w₁).2, ← (hxw w₂).2]; exact funext fun i ↦ congrFun h i.castSucc
  rw [weightedPrefixSum_def, weightedPrefixSum_def, Finset.mul_sum, ← Finset.sum_attach Sₙ]
  calc
    (∑ w ∈ Sₙ.attach, rmin ^ s * PiNat.wordWeight r (List.ofFn w.val) ^ s)
        ≤ ∑ w ∈ Sₙ.attach, PiNat.wordWeight r (List.ofFn (extW w)) ^ s := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hprod : (∏ i : Fin n, r (extW w i.castSucc) ^ s) = ∏ i : Fin n, r (w.val i) ^ s :=
        Finset.prod_congr rfl fun i _ ↦ by dsimp [extW]; rw [congrFun (hxw w).2 i]
      rw [wordWeight_ofFn_rpow_eq_prod (fun a ↦ (hr0 a).le) s (extW w), Fin.prod_univ_castSucc,
        hprod, ← wordWeight_ofFn_rpow_eq_prod (fun a ↦ (hr0 a).le) s w.val, mul_comm (rmin ^ s)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hrmin0 (Finset.inf'_le r (Finset.mem_univ _)) hs)
        (Real.rpow_nonneg (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) s)
    _ = ∑ u ∈ Sₙ.attach.image extW, PiNat.wordWeight r (List.ofFn u) ^ s :=
      (Finset.sum_image (f := fun u ↦ PiNat.wordWeight r (List.ofFn u) ^ s)
        fun _ _ _ _ h ↦ hext_inj h).symm
    _ ≤ ∑ u ∈ Sₙ₁, PiNat.wordWeight r (List.ofFn u) ^ s :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun u hu ↦ by rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩; exact hext_mem w)
        fun _ _ _ ↦ Real.rpow_nonneg (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) s

/-- Exponent-shift lower bound: for `[Nonempty A]`, `0 < r a`, and `s ≤ t`,
`r_min ^ ((t - s) * n) * weightedPrefixSum r X s n ≤ weightedPrefixSum r X t n`. -/
theorem pow_inf_mul_weightedPrefixSum_le [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (X : Set (ℕ → A)) {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    (Finset.univ.inf' Finset.univ_nonempty r) ^ ((t - s) * (n : ℝ)) *
        weightedPrefixSum r X s n ≤ weightedPrefixSum r X t n := by
  classical
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hr0 a
  rw [weightedPrefixSum_def, weightedPrefixSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hw0 : 0 < PiNat.wordWeight r (List.ofFn w) := PiNat.wordWeight_pos hr0 _
  rw [show rmin ^ ((t - s) * (n : ℝ)) = (rmin ^ n) ^ (t - s) by
    rw [mul_comm, Real.rpow_mul hrmin0.le, Real.rpow_natCast]]
  conv_rhs => rw [show t = (t - s) + s from (sub_add_cancel t s).symm, Real.rpow_add hw0]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (pow_nonneg hrmin0.le n) ?_
    (sub_nonneg.mpr hst)) (Real.rpow_nonneg hw0.le s)
  simpa using PiNat.pow_inf_le_wordWeight (fun a ↦ (hr0 a).le) (List.ofFn w)

/-- Exponent-shift upper bound: for `[Nonempty A]`, `0 < r a`, and `s ≤ t`,
`weightedPrefixSum r X t n ≤ r_max ^ ((t - s) * n) * weightedPrefixSum r X s n`. -/
theorem weightedPrefixSum_le_pow_sup_mul [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (X : Set (ℕ → A)) {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    weightedPrefixSum r X t n ≤
      (Finset.univ.sup' Finset.univ_nonempty r) ^ ((t - s) * (n : ℝ)) *
        weightedPrefixSum r X s n := by
  classical
  set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax0 : 0 < rmax :=
    (hr0 (Classical.arbitrary A)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
  rw [weightedPrefixSum_def, weightedPrefixSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hw0 : 0 < PiNat.wordWeight r (List.ofFn w) := PiNat.wordWeight_pos hr0 _
  rw [show rmax ^ ((t - s) * (n : ℝ)) = (rmax ^ n) ^ (t - s) by
    rw [mul_comm, Real.rpow_mul hrmax0.le, Real.rpow_natCast]]
  conv_lhs => rw [show t = (t - s) + s from (sub_add_cancel t s).symm, Real.rpow_add hw0]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw0.le ?_ (sub_nonneg.mpr hst))
    (Real.rpow_nonneg hw0.le s)
  simpa using PiNat.wordWeight_le_pow_sup (fun a ↦ (hr0 a).le) (List.ofFn w)

/-- **Submultiplicativity of `weightedPrefixSum`**: if `X ⊆ ℕ → A` is `shift 1`-invariant and
`0 ≤ r a`, then
`weightedPrefixSum r X s (m + n) ≤ weightedPrefixSum r X s m * weightedPrefixSum r X s n`. -/
theorem weightedPrefixSum_add_le_mul {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a) {X : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) X X) (s : ℝ) (m n : ℕ) :
    weightedPrefixSum r X s (m + n) ≤
      weightedPrefixSum r X s m * weightedPrefixSum r X s n := by
  classical
  let Sm := Finset.univ.filter (· ∈ prefixBlocks X m)
  let Sn := Finset.univ.filter (· ∈ prefixBlocks X n)
  let Smn := Finset.univ.filter (· ∈ prefixBlocks X (m + n))
  let split : (Fin (m + n) → A) → (Fin m → A) × (Fin n → A) :=
    fun w ↦ (fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j))
  have hinj : Function.Injective split := fun w₁ w₂ h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext ⟨k, hk⟩
    by_cases hkm : k < m
    · exact congrFun h1 ⟨k, hkm⟩
    · have hk' : Fin.natAdd m ⟨k - m, by omega⟩ = ⟨k, hk⟩ := by ext; simp [Fin.natAdd]; omega
      rw [← hk']; exact congrFun h2 ⟨k - m, by omega⟩
  have hsub : Smn.image split ⊆ Sm ×ˢ Sn := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases mem_prefixBlocks_iff.mp (Finset.mem_filter.mp hw).2 with ⟨x, hx, rfl⟩
    refine Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_prefixBlocks_iff.mpr ⟨x, hx, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_prefixBlocks_iff.mpr ⟨shift m x, mapsTo_shift_of_mapsTo_one hinv m hx, ?_⟩⟩⟩
    ext j; simp [split, shift_apply]
  rw [weightedPrefixSum_def, weightedPrefixSum_def, weightedPrefixSum_def, Finset.sum_mul_sum,
    ← Finset.sum_product']
  calc
    (∑ w ∈ Smn, PiNat.wordWeight r (List.ofFn w) ^ s)
        = ∑ w ∈ Smn, PiNat.wordWeight r (List.ofFn (split w).1) ^ s *
            PiNat.wordWeight r (List.ofFn (split w).2) ^ s := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [wordWeight_ofFn_rpow_eq_prod hr0, wordWeight_ofFn_rpow_eq_prod hr0,
        wordWeight_ofFn_rpow_eq_prod hr0, Fin.prod_univ_add]
    _ = ∑ p ∈ Smn.image split,
          PiNat.wordWeight r (List.ofFn p.1) ^ s * PiNat.wordWeight r (List.ofFn p.2) ^ s :=
      (Finset.sum_image (f := fun p : (Fin m → A) × (Fin n → A) ↦
        PiNat.wordWeight r (List.ofFn p.1) ^ s * PiNat.wordWeight r (List.ofFn p.2) ^ s)
        fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑ p ∈ Sm ×ˢ Sn,
          PiNat.wordWeight r (List.ofFn p.1) ^ s * PiNat.wordWeight r (List.ofFn p.2) ^ s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
        mul_nonneg (Real.rpow_nonneg (PiNat.wordWeight_nonneg hr0 _) s)
          (Real.rpow_nonneg (PiNat.wordWeight_nonneg hr0 _) s)

end WeightedPrefixSum

/-! ### 2. Weighted subshift pressure, Fekete limit, entropy bridge, and Bowen--Barreira root -/

section PressureAndRoot

variable {A : Type*} [Fintype A]

/-- **Weighted subshift pressure** of `X ⊆ ℕ → A` with weights `r : A → ℝ` at exponent `s : ℝ`:
defined for nonempty `X` as `sInf` of `Real.log (weightedPrefixSum r X s (n + 1)) / (n + 1)` over
`n : ℕ`, and `0` when `X = ∅`. -/
@[expose]
def weightedSubshiftPressure (r : A → ℝ) (X : Set (ℕ → A)) (s : ℝ) : ℝ := by
  classical
  exact if X.Nonempty then
    sInf ((fun n : ℕ ↦ Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1)) '' Set.univ)
  else 0

/-- Definitional expansion of `weightedSubshiftPressure`. -/
theorem weightedSubshiftPressure_def (r : A → ℝ) (X : Set (ℕ → A)) (s : ℝ) :
    weightedSubshiftPressure r X s = by
      classical
      exact if X.Nonempty then
        sInf ((fun n : ℕ ↦ Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1)) '' Set.univ)
      else 0 := rfl

/-- On the empty configuration set, `weightedSubshiftPressure` is `0`. -/
@[simp, grind =]
theorem weightedSubshiftPressure_empty (r : A → ℝ) (s : ℝ) :
    weightedSubshiftPressure r (∅ : Set (ℕ → A)) s = 0 := by
  classical simp [weightedSubshiftPressure_def]

/-- For nonempty `X`, `weightedSubshiftPressure r X s` equals
`sInf ((fun n : ℕ ↦ Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1)) '' Set.univ)`. -/
theorem weightedSubshiftPressure_of_nonempty {r : A → ℝ} {X : Set (ℕ → A)} (hX : X.Nonempty)
    (s : ℝ) :
    weightedSubshiftPressure r X s =
      sInf ((fun n : ℕ ↦
        Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1)) '' Set.univ) := by
  classical simp [weightedSubshiftPressure_def, hX]

private lemma image_succ_eq_image_Ici_one (f : ℕ → ℝ) :
    ((fun n : ℕ ↦ f (n + 1)) '' Set.univ) = f '' Set.Ici 1 := by
  ext y; simp only [mem_image, mem_univ, true_and, mem_Ici]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, Nat.le_add_left 1 n, hn⟩,
    fun ⟨m, hm, hy⟩ ↦ ⟨m - 1, by rwa [Nat.sub_add_cancel hm]⟩⟩

/-- Equivalent formulation of `weightedSubshiftPressure` over `Set.Ici (1 : ℕ)`. -/
theorem weightedSubshiftPressure_eq_sInf_Ici {r : A → ℝ} {X : Set (ℕ → A)} (hX : X.Nonempty)
    (s : ℝ) :
    weightedSubshiftPressure r X s =
      sInf ((fun n : ℕ ↦ Real.log (weightedPrefixSum r X s n) / (n : ℝ)) '' Set.Ici 1) := by
  rw [weightedSubshiftPressure_of_nonempty hX,
    ← image_succ_eq_image_Ici_one (fun n : ℕ ↦ Real.log (weightedPrefixSum r X s n) / (n : ℝ))]
  simp [Nat.cast_add, Nat.cast_one]

/-- Over a discrete alphabet, `weightedSubshiftPressure` is invariant under topological closure. -/
@[simp]
theorem weightedSubshiftPressure_closure [TopologicalSpace A] [DiscreteTopology A] (r : A → ℝ)
    (X : Set (ℕ → A)) (s : ℝ) :
    weightedSubshiftPressure r (closure X) s = weightedSubshiftPressure r X s := by
  classical simp [weightedSubshiftPressure_def, closure_nonempty_iff]

private lemma log_div_succ_ge_of_nonempty {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {X : Set (ℕ → A)}
    (hX : X.Nonempty) (s : ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, B ≤ Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1) := by
  have ⟨x₀, _⟩ := hX
  have _ : Nonempty A := ⟨x₀ 0⟩
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hr0 a
  have hrmax0 : 0 < rmax := (hr0 (x₀ 0)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
  rcases le_or_gt 0 s with hs | hs
  · refine ⟨s * Real.log rmin, fun n ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := pow_inf_mul_weightedPrefixSum_le hr0 X hs (n + 1)
    rw [sub_zero, weightedPrefixSum_zero_exp] at h1
    have hwc : (1 : ℝ) ≤ (wordComplexity X (n + 1) : ℝ) := by
      exact_mod_cast one_le_wordComplexity hX (n + 1)
    have h2 : rmin ^ (s * ((n + 1 : ℕ) : ℝ)) ≤ weightedPrefixSum r X s (n + 1) :=
      (le_mul_of_one_le_right (Real.rpow_pos_of_pos hrmin0 _).le hwc).trans h1
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hrmin0 _) h2
    rw [Real.log_rpow hrmin0, Nat.cast_add, Nat.cast_one] at hlog
    rw [le_div_iff₀ hn1]; linarith
  · refine ⟨s * Real.log rmax, fun n ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := weightedPrefixSum_le_pow_sup_mul hr0 X hs.le (n + 1)
    rw [zero_sub, weightedPrefixSum_zero_exp] at h1
    have hwc : (1 : ℝ) ≤ (wordComplexity X (n + 1) : ℝ) := by
      exact_mod_cast one_le_wordComplexity hX (n + 1)
    have hZS : 0 < weightedPrefixSum r X s (n + 1) := weightedPrefixSum_pos hr0 hX s (n + 1)
    have hlog := Real.log_le_log zero_lt_one (hwc.trans h1)
    rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos hrmax0 _).ne' hZS.ne',
      Real.log_rpow hrmax0, Nat.cast_add, Nat.cast_one] at hlog
    rw [le_div_iff₀ hn1]; linarith

/-- Explicit lower boundedness of the normalized logarithmic partition sums defining
`weightedSubshiftPressure`, ensuring `sInf` is never evaluated on an unbounded-below set. -/
theorem bddBelow_log_weightedPrefixSum_div {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {X : Set (ℕ → A)}
    (hX : X.Nonempty) (s : ℝ) :
    BddBelow ((fun n : ℕ ↦
      Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1)) '' Set.univ) := by
  obtain ⟨B, hB⟩ := log_div_succ_ge_of_nonempty hr0 hX s
  exact ⟨B, by rintro _ ⟨n, _, rfl⟩; exact hB n⟩

private lemma bddBelow_range_log_weightedPrefixSum_div {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    {X : Set (ℕ → A)} (hX : X.Nonempty) (s : ℝ) :
    BddBelow (range fun n : ℕ ↦ Real.log (weightedPrefixSum r X s n) / (n : ℝ)) := by
  obtain ⟨B, hB⟩ := log_div_succ_ge_of_nonempty hr0 hX s
  refine ⟨min 0 B, ?_⟩
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp [weightedPrefixSum_zero hX]
  | succ n => exact (min_le_right 0 B).trans (by simpa [Nat.cast_add, Nat.cast_one] using hB n)

/-- For every `n : ℕ`, `weightedSubshiftPressure r X s` bounds
`Real.log (weightedPrefixSum r X s (n + 1)) / (n + 1)` from below. -/
theorem weightedSubshiftPressure_le_div {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {X : Set (ℕ → A)}
    (hX : X.Nonempty) (s : ℝ) (n : ℕ) :
    weightedSubshiftPressure r X s ≤
      Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1) := by
  rw [weightedSubshiftPressure_of_nonempty hX]
  exact csInf_le (bddBelow_log_weightedPrefixSum_div hr0 hX s) ⟨n, mem_univ n, rfl⟩

/-- Subset monotonicity of `weightedSubshiftPressure` on nonempty subsets. -/
theorem weightedSubshiftPressure_mono_set {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {X Y : Set (ℕ → A)}
    (hX : X.Nonempty) (hXY : X ⊆ Y) (s : ℝ) :
    weightedSubshiftPressure r X s ≤ weightedSubshiftPressure r Y s := by
  rw [weightedSubshiftPressure_of_nonempty (hX.mono hXY)]
  refine le_csInf ⟨_, ⟨0, mem_univ 0, rfl⟩⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact (weightedSubshiftPressure_le_div hr0 hX s n).trans <|
    div_le_div_of_nonneg_right
      (Real.log_le_log (weightedPrefixSum_pos hr0 hX s (n + 1))
        (weightedPrefixSum_mono_set (fun a ↦ (hr0 a).le) hXY s (n + 1))) (by positivity)

/-- **Subadditivity of `n ↦ Real.log (weightedPrefixSum r X s n)`** for nonempty `shift 1`-invariant
sets `X ⊆ ℕ → A` and strictly positive weights `0 < r a`. -/
theorem log_weightedPrefixSum_subadditive {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {X : Set (ℕ → A)}
    (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) (s : ℝ) :
    Subadditive (fun n : ℕ ↦ Real.log (weightedPrefixSum r X s n)) := fun m n ↦ by
  have hm := weightedPrefixSum_pos hr0 hX s m
  have hn := weightedPrefixSum_pos hr0 hX s n
  have hmn := weightedPrefixSum_pos hr0 hX s (m + n)
  exact (Real.log_le_log hmn
    (weightedPrefixSum_add_le_mul (fun a ↦ (hr0 a).le) hinv s m n)).trans_eq
    (Real.log_mul hm.ne' hn.ne')

/-- **Fekete limit theorem for `weightedSubshiftPressure`**: for nonempty `shift 1`-invariant
`X ⊆ ℕ → A` and `0 < r a`, `Real.log (weightedPrefixSum r X s n) / n` tends to
`weightedSubshiftPressure r X s`. -/
theorem tendsto_log_weightedPrefixSum_div {r : A → ℝ} (hr0 : ∀ a, 0 < r a) {X : Set (ℕ → A)}
    (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (weightedPrefixSum r X s n) / (n : ℝ)) atTop
      (𝓝 (weightedSubshiftPressure r X s)) := by
  have hsub := log_weightedPrefixSum_subadditive hr0 hX hinv s
  have hbdd := bddBelow_range_log_weightedPrefixSum_div hr0 hX s
  have htend := hsub.tendsto_lim hbdd
  have hlim_eq : hsub.lim = weightedSubshiftPressure r X s := by
    rw [weightedSubshiftPressure_eq_sInf_Ici hX]
    refine le_antisymm (le_csInf (nonempty_Ici.image _) ?_) ?_
    · rintro _ ⟨n, hn, rfl⟩
      exact hsub.lim_le_div hbdd (Nat.one_le_iff_ne_zero.mp hn)
    · refine ge_of_tendsto htend ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      exact csInf_le (hbdd.mono (image_subset_range _ _)) ⟨n, hn, rfl⟩
  rwa [← hlim_eq]

/-- At exponent `s = 0`, any nonempty configuration set has nonnegative weighted pressure. -/
theorem weightedSubshiftPressure_zero_nonneg (r : A → ℝ) {X : Set (ℕ → A)} (hX : X.Nonempty) :
    0 ≤ weightedSubshiftPressure r X 0 := by
  rw [weightedSubshiftPressure_eq_sInf_Ici hX]
  simpa using sInf_log_wordComplexity_div_nonneg hX

/-- **Entropy specialization at `s = 0`**: for a nonempty `shift 1`-invariant set `X ⊆ ℕ → A` over
a finite discrete uniform alphabet, `weightedSubshiftPressure r X 0` (in `EReal`) equals
Bowen--Dinaburg topological cover entropy `Dynamics.coverEntropy (shift 1) X`. -/
theorem coe_weightedSubshiftPressure_zero_eq_coverEntropy [UniformSpace A] [DiscreteUniformity A]
    (r : A → ℝ) {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    ((weightedSubshiftPressure r X 0 : ℝ) : EReal) = Dynamics.coverEntropy (shift (1 : ℕ)) X := by
  rw [weightedSubshiftPressure_eq_sInf_Ici hX,
    coverEntropy_shift_eq_sInf_log_wordComplexity hX hinv]
  simp

/-- Upper difference bound on `weightedSubshiftPressure`: for `s ≤ t` and `X.Nonempty`,
`weightedSubshiftPressure r X t - weightedSubshiftPressure r X s ≤ (t - s) * Real.log r_max`. -/
theorem weightedSubshiftPressure_sub_le [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    {X : Set (ℕ → A)} (hX : X.Nonempty) {s t : ℝ} (hst : s ≤ t) :
    weightedSubshiftPressure r X t - weightedSubshiftPressure r X s ≤
      (t - s) * Real.log (Finset.univ.sup' Finset.univ_nonempty r) := by
  set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax0 : 0 < rmax :=
    (hr0 (Classical.arbitrary A)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
  suffices weightedSubshiftPressure r X t - (t - s) * Real.log rmax ≤
      weightedSubshiftPressure r X s by linarith
  rw [weightedSubshiftPressure_of_nonempty hX s]
  refine le_csInf ⟨_, ⟨0, mem_univ 0, rfl⟩⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hZs := weightedPrefixSum_pos hr0 hX s (n + 1)
  have hle := Real.log_le_log (weightedPrefixSum_pos hr0 hX t (n + 1))
    (weightedPrefixSum_le_pow_sup_mul hr0 X hst (n + 1))
  rw [Real.log_mul (Real.rpow_pos_of_pos hrmax0 _).ne' hZs.ne', Real.log_rpow hrmax0,
    Nat.cast_add, Nat.cast_one] at hle
  have hdiv : Real.log (weightedPrefixSum r X t (n + 1)) / ((n : ℝ) + 1) ≤
      (t - s) * Real.log rmax + Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1) := by
    rw [div_le_iff₀ hn1, add_mul, div_mul_cancel₀ _ hn1.ne']; linarith
  linarith [weightedSubshiftPressure_le_div hr0 hX t n]

/-- Lower difference bound on `weightedSubshiftPressure`: for `s ≤ t` and `X.Nonempty`,
`(t - s) * Real.log r_min ≤ weightedSubshiftPressure r X t - weightedSubshiftPressure r X s`. -/
theorem le_weightedSubshiftPressure_sub [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    {X : Set (ℕ → A)} (hX : X.Nonempty) {s t : ℝ} (hst : s ≤ t) :
    (t - s) * Real.log (Finset.univ.inf' Finset.univ_nonempty r) ≤
      weightedSubshiftPressure r X t - weightedSubshiftPressure r X s := by
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hr0 a
  rw [le_sub_iff_add_le', weightedSubshiftPressure_of_nonempty hX t]
  refine le_csInf ⟨_, ⟨0, mem_univ 0, rfl⟩⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hZs := weightedPrefixSum_pos hr0 hX s (n + 1)
  have hle := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hrmin0 _) hZs)
    (pow_inf_mul_weightedPrefixSum_le hr0 X hst (n + 1))
  rw [Real.log_mul (Real.rpow_pos_of_pos hrmin0 _).ne' hZs.ne', Real.log_rpow hrmin0,
    Nat.cast_add, Nat.cast_one] at hle
  have hdiv : (t - s) * Real.log rmin +
      Real.log (weightedPrefixSum r X s (n + 1)) / ((n : ℝ) + 1) ≤
      Real.log (weightedPrefixSum r X t (n + 1)) / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn1, add_mul, div_mul_cancel₀ _ hn1.ne']; linarith
  linarith [weightedSubshiftPressure_le_div hr0 hX s n]

/-- **Global Lipschitz continuity of `weightedSubshiftPressure`** with Lipschitz constant
`-Real.log r_min` when `0 < r a < 1` and `X` is nonempty. -/
theorem lipschitzWith_weightedSubshiftPressure [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) {X : Set (ℕ → A)} (hX : X.Nonempty) :
    LipschitzWith
      ⟨-Real.log (Finset.univ.inf' Finset.univ_nonempty r),
        neg_nonneg.mpr (Real.log_nonpos
          (le_of_lt ((Finset.lt_inf'_iff _).mpr fun a _ ↦ hr0 a))
          (le_of_lt ((Finset.inf'_lt_iff _).mpr
            ⟨Classical.arbitrary A, Finset.mem_univ _, hr1 _⟩)))⟩
      (weightedSubshiftPressure r X) := by
  set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a
  have hrmax0 : 0 < rmax :=
    (hr0 (Classical.arbitrary A)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
  have hlog_max_neg : Real.log rmax < 0 := Real.log_neg hrmax0 hrmax1
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  change dist (weightedSubshiftPressure r X s) (weightedSubshiftPressure r X t) ≤
    -Real.log (Finset.univ.inf' Finset.univ_nonempty r) * dist s t
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total s t with hst | hts
  · have h1 := le_weightedSubshiftPressure_sub hr0 hX hst
    have h2 : weightedSubshiftPressure r X t - weightedSubshiftPressure r X s ≤ 0 :=
      (weightedSubshiftPressure_sub_le hr0 hX hst).trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) hlog_max_neg.le)
    rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h1 := le_weightedSubshiftPressure_sub hr0 hX hts
    have h2 : weightedSubshiftPressure r X s - weightedSubshiftPressure r X t ≤ 0 :=
      (weightedSubshiftPressure_sub_le hr0 hX hts).trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts) hlog_max_neg.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `s ↦ weightedSubshiftPressure r X s` when `0 < r a < 1`. -/
@[fun_prop]
theorem continuous_weightedSubshiftPressure {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) (X : Set (ℕ → A)) :
    Continuous (weightedSubshiftPressure r X) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · have heq : weightedSubshiftPressure r (∅ : Set (ℕ → A)) = fun _ ↦ 0 :=
      funext (weightedSubshiftPressure_empty r)
    rw [heq]; exact continuous_const
  · have ⟨x₀, _⟩ := hX
    have _ : Nonempty A := ⟨x₀ 0⟩
    exact (lipschitzWith_weightedSubshiftPressure hr0 hr1 hX).continuous

/-- **Strict antitonicity of `weightedSubshiftPressure`**: when `0 < r a < 1` and `X` is nonempty,
`s ↦ weightedSubshiftPressure r X s` is strictly decreasing on `ℝ`. -/
theorem strictAnti_weightedSubshiftPressure {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) {X : Set (ℕ → A)} (hX : X.Nonempty) :
    StrictAnti (weightedSubshiftPressure r X) := by
  have ⟨x₀, _⟩ := hX
  have _ : Nonempty A := ⟨x₀ 0⟩
  set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax0 : 0 < rmax := (hr0 (x₀ 0)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
  have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a
  intro s t hst
  have hdiff := weightedSubshiftPressure_sub_le hr0 hX hst.le
  have hneg : (t - s) * Real.log rmax < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hst) (Real.log_neg hrmax0 hrmax1)
  linarith

/-- **Coercivity of `weightedSubshiftPressure` at `+∞`**: when `0 < r a < 1` and `X` is nonempty,
`weightedSubshiftPressure r X s → -∞` as `s → +∞`. -/
theorem tendsto_weightedSubshiftPressure_atTop_atBot {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) {X : Set (ℕ → A)} (hX : X.Nonempty) :
    Tendsto (weightedSubshiftPressure r X) atTop atBot := by
  have ⟨x₀, _⟩ := hX
  have _ : Nonempty A := ⟨x₀ 0⟩
  set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax0 : 0 < rmax := (hr0 (x₀ 0)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
  have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a
  have hlin : Tendsto (fun t : ℝ ↦ weightedSubshiftPressure r X 0 + t * Real.log rmax)
      atTop atBot :=
    tendsto_const_nhds.add_atBot
      (tendsto_id.atTop_mul_const_of_neg (Real.log_neg hrmax0 hrmax1))
  refine tendsto_atBot_mono' atTop ?_ hlin
  refine (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
  have h := weightedSubshiftPressure_sub_le hr0 hX ht
  dsimp only; linarith

/-- **Bowen--Barreira critical dimension exponent** of `X ⊆ ℕ → A` with weights `r : A → ℝ`:
`sInf {s : ℝ | 0 ≤ s ∧ weightedSubshiftPressure r X s ≤ 0}`. -/
@[expose]
def weightedSubshiftDim (r : A → ℝ) (X : Set (ℕ → A)) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ weightedSubshiftPressure r X s ≤ 0}

/-- Definitional expansion of `weightedSubshiftDim`. -/
theorem weightedSubshiftDim_def (r : A → ℝ) (X : Set (ℕ → A)) :
    weightedSubshiftDim r X = sInf {s : ℝ | 0 ≤ s ∧ weightedSubshiftPressure r X s ≤ 0} := rfl

/-- On the empty configuration set, `weightedSubshiftDim` is `0`. -/
@[simp, grind =]
theorem weightedSubshiftDim_empty (r : A → ℝ) :
    weightedSubshiftDim r (∅ : Set (ℕ → A)) = 0 := by
  have heq : {s : ℝ | 0 ≤ s ∧ weightedSubshiftPressure r (∅ : Set (ℕ → A)) s ≤ 0} = Ici 0 := by
    ext s; simp
  rw [weightedSubshiftDim_def, heq, csInf_Ici]

/-- Over a discrete alphabet, `weightedSubshiftDim` is invariant under topological closure. -/
@[simp]
theorem weightedSubshiftDim_closure [TopologicalSpace A] [DiscreteTopology A] (r : A → ℝ)
    (X : Set (ℕ → A)) : weightedSubshiftDim r (closure X) = weightedSubshiftDim r X := by
  simp [weightedSubshiftDim_def]

private lemma exists_pressure_eq_zero {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {X : Set (ℕ → A)} (hX : X.Nonempty) : ∃ s ≥ 0, weightedSubshiftPressure r X s = 0 := by
  have h0 : 0 ≤ weightedSubshiftPressure r X 0 := weightedSubshiftPressure_zero_nonneg r hX
  have htend := tendsto_weightedSubshiftPressure_atTop_atBot hr0 hr1 hX
  obtain ⟨T, hT0, hPT⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (htend.eventually (eventually_le_atBot 0))).exists
  obtain ⟨s, hsIcc, hs0⟩ := intermediate_value_Icc' hT0
    (continuous_weightedSubshiftPressure hr0 hr1 X).continuousOn ⟨hPT, h0⟩
  exact ⟨s, hsIcc.1, hs0⟩

/-- `weightedSubshiftDim r X` is always nonnegative when `0 < r a < 1`. -/
theorem weightedSubshiftDim_nonneg {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    (X : Set (ℕ → A)) : 0 ≤ weightedSubshiftDim r X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · obtain ⟨s, hs0, hPs⟩ := exists_pressure_eq_zero hr0 hr1 hX
    rw [weightedSubshiftDim_def]
    exact le_csInf ⟨s, hs0, hPs.le⟩ fun _ ht ↦ ht.1

/-- **Bowen's pressure equation**: for nonempty `X` and `0 < r a < 1`,
`weightedSubshiftPressure r X (weightedSubshiftDim r X) = 0`. -/
@[simp]
theorem weightedSubshiftPressure_weightedSubshiftDim {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) {X : Set (ℕ → A)} (hX : X.Nonempty) :
    weightedSubshiftPressure r X (weightedSubshiftDim r X) = 0 := by
  obtain ⟨s₀, hs₀_nonneg, hPs₀⟩ := exists_pressure_eq_zero hr0 hr1 hX
  have hanti := strictAnti_weightedSubshiftPressure hr0 hr1 hX
  have hset : {s : ℝ | 0 ≤ s ∧ weightedSubshiftPressure r X s ≤ 0} = Ici s₀ := by
    ext s; rw [mem_Ici]
    change (0 ≤ s ∧ weightedSubshiftPressure r X s ≤ 0) ↔ s₀ ≤ s
    refine ⟨fun ⟨_, hPs⟩ ↦ ?_, fun hle ↦ ⟨hs₀_nonneg.trans hle, hPs₀ ▸ hanti.antitone hle⟩⟩
    by_contra hlt; push Not at hlt; exact (hPs₀ ▸ hanti hlt).not_ge hPs
  rwa [weightedSubshiftDim_def, hset, csInf_Ici]

/-- **Uniqueness of the Bowen--Barreira root**: for nonempty `X` and `0 < r a < 1`, any `s : ℝ`
with `weightedSubshiftPressure r X s = 0` equals `weightedSubshiftDim r X`. -/
theorem eq_weightedSubshiftDim_of_pressure_eq_zero {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) {X : Set (ℕ → A)} (hX : X.Nonempty) {s : ℝ}
    (hs : weightedSubshiftPressure r X s = 0) : s = weightedSubshiftDim r X :=
  (strictAnti_weightedSubshiftPressure hr0 hr1 hX).injective
    (hs.trans (weightedSubshiftPressure_weightedSubshiftDim hr0 hr1 hX).symm)

/-- Subset monotonicity of `weightedSubshiftDim`: if `X ⊆ Y` and `0 < r a < 1`, then
`weightedSubshiftDim r X ≤ weightedSubshiftDim r Y`. -/
theorem weightedSubshiftDim_mono_set {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {X Y : Set (ℕ → A)} (hXY : X ⊆ Y) :
    weightedSubshiftDim r X ≤ weightedSubshiftDim r Y := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simpa using weightedSubshiftDim_nonneg hr0 hr1 Y
  · have hY : Y.Nonempty := hX.mono hXY
    rw [weightedSubshiftDim_def]
    refine csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨weightedSubshiftDim_nonneg hr0 hr1 Y, ?_⟩
    exact (weightedSubshiftPressure_mono_set hr0 hX hXY _).trans_eq
      (weightedSubshiftPressure_weightedSubshiftDim hr0 hr1 hY)

/-- At the critical exponent `s = weightedSubshiftDim r X`, every partition sum satisfies
`1 ≤ weightedPrefixSum r X (weightedSubshiftDim r X) n` whenever `X` is nonempty and `0 < r a < 1`.
-/
theorem one_le_weightedPrefixSum_weightedSubshiftDim {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) {X : Set (ℕ → A)} (hX : X.Nonempty) (n : ℕ) :
    1 ≤ weightedPrefixSum r X (weightedSubshiftDim r X) n := by
  cases n with
  | zero => simp [weightedPrefixSum_zero hX]
  | succ m =>
    have hdiv := weightedSubshiftPressure_le_div hr0 hX (weightedSubshiftDim r X) m
    rw [weightedSubshiftPressure_weightedSubshiftDim hr0 hr1 hX,
      le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1), zero_mul] at hdiv
    exact (Real.log_nonneg_iff (weightedPrefixSum_pos hr0 hX _ (m + 1))).mp hdiv

/-- For nonempty `X` and `0 < r a < 1`, `weightedSubshiftDim r X = 0` iff
`weightedSubshiftPressure r X 0 = 0`. -/
theorem weightedSubshiftDim_eq_zero_iff_pressure_zero {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) {X : Set (ℕ → A)} (hX : X.Nonempty) :
    weightedSubshiftDim r X = 0 ↔ weightedSubshiftPressure r X 0 = 0 :=
  ⟨fun h ↦ by simpa [h] using weightedSubshiftPressure_weightedSubshiftDim hr0 hr1 hX,
    fun h ↦ (eq_weightedSubshiftDim_of_pressure_eq_zero hr0 hr1 hX h).symm⟩

/-- **Zero-dimension vs. zero-entropy equivalence**: for a nonempty `shift 1`-invariant set
`X ⊆ ℕ → A` over a finite discrete uniform alphabet with `0 < r a < 1`,
`weightedSubshiftDim r X = 0` iff `Dynamics.coverEntropy (shift 1) X = 0`. -/
theorem weightedSubshiftDim_eq_zero_iff_coverEntropy_eq_zero [UniformSpace A]
    [DiscreteUniformity A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    weightedSubshiftDim r X = 0 ↔ Dynamics.coverEntropy (shift (1 : ℕ)) X = 0 := by
  rw [weightedSubshiftDim_eq_zero_iff_pressure_zero hr0 hr1 hX,
    ← coe_weightedSubshiftPressure_zero_eq_coverEntropy r hX hinv, EReal.coe_eq_zero]

end PressureAndRoot

/-! ### 3. Bowen--Barreira Hausdorff dimension theorem and bi-Lipschitz transfer -/

section BowenBarreiraDimension

private lemma sum_finset_geom_half_le_two (S : Finset ℕ) :
    (∑ n ∈ S, (1 / 2 : ℝ) ^ n) ≤ 2 := by
  have hrange : ∀ N : ℕ, (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  let N := S.sup id + 1
  have hsub : S ⊆ Finset.range N := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((hrange N).le.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]))

private lemma sum_Icc_pow_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (a b : ℕ) :
    (∑ k ∈ Finset.Icc a b, θ ^ k) ≤ (1 - θ)⁻¹ * θ ^ a := by
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
  let K := b + 1 - a
  have hrange : (1 - θ) * ∑ j ∈ Finset.range K, θ ^ j = 1 - θ ^ K := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hrange_le : (∑ j ∈ Finset.range K, θ ^ j) ≤ (1 - θ)⁻¹ := by
    rw [← mul_le_mul_iff_right₀ h1, hrange, mul_inv_cancel₀ h1.ne']
    linarith [pow_nonneg hθ0 K]
  have hsub : Finset.Icc a b ⊆ (Finset.range K).image (fun j ↦ a + j) := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hka, hkb⟩
    exact Finset.mem_image.mpr ⟨k - a, Finset.mem_range.mpr (by omega), by omega⟩
  calc
    (∑ k ∈ Finset.Icc a b, θ ^ k)
        ≤ ∑ k ∈ (Finset.range K).image (fun j ↦ a + j), θ ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hθ0 _
    _ = θ ^ a * ∑ j ∈ Finset.range K, θ ^ j := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
      simp_rw [pow_add, ← Finset.mul_sum]
    _ ≤ (1 - θ)⁻¹ * θ ^ a := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hrange_le (pow_nonneg hθ0 a)

private lemma exists_finite_wordCylinder_cover_lt_one
    {A : Type*} [Fintype A] [Nontrivial A] [TopologicalSpace A] [DiscreteTopology A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {X : Set (ℕ → A)} (hXclosed : IsClosed X) {α : ℝ} (hα : 0 < α)
    (t : ℕ → Set (ℕ → A)) (ht_cov : X ⊆ ⋃ n, t n)
    (ht_diam : ∀ n, @Metric.ediam (ℕ → A)
      (PiNat.weightedSymMetricSpace r hr0 hr1).toEDist (t n) ≤ ENNReal.ofReal (1 / 2))
    (ht_sum : (∑' n, ⨆ _ : (t n).Nonempty, @Metric.ediam (ℕ → A)
      (PiNat.weightedSymMetricSpace r hr0 hr1).toEDist (t n) ^ α) < ENNReal.ofReal (1 / 4)) :
    ∃ F : Finset (List A), (∀ v ∈ F, 1 ≤ v.length) ∧
      X ⊆ ⋃ v ∈ F, PiNat.wordCylinder v ∧ (∑ v ∈ F, PiNat.wordWeight r v ^ α) < 1 := by
  classical
  let _ : MetricSpace (ℕ → A) := PiNat.weightedSymMetricSpace r hr0 hr1
  set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax0 : 0 < rmax :=
    (hr0 (Classical.arbitrary A)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
  have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a
  let I := {i : ℕ // (t i).Nonempty}
  have hcyl : ∀ i : I, ∃ w : List A, 1 ≤ w.length ∧ t i.val ⊆ PiNat.wordCylinder w ∧
      ENNReal.ofReal (PiNat.wordWeight r w ^ α) ≤
        (⨆ _ : (t i.val).Nonempty, Metric.ediam (t i.val) ^ α) +
          ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i.val) := by
    intro ⟨i, x, hx⟩
    by_cases hd0 : Metric.ediam (t i) = 0
    · have hsing : t i ⊆ {x} := fun y hy ↦
        edist_eq_zero.mp (le_antisymm ((Metric.edist_le_ediam_of_mem hy hx).trans_eq hd0) zero_le)
      have hrα1 : rmax ^ α < 1 := Real.rpow_lt_one hrmax0.le hrmax1 hα
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (1 / 4) * (1 / 2) ^ i)
        hrα1
      let w : List A := List.ofFn (fun j : Fin (m + 1) ↦ x j.val)
      refine ⟨w, by simp [w], hsing.trans (singleton_subset_iff.mpr
        (PiNat.mem_wordCylinder_iff.mpr fun j _ ↦ by simp only [w, List.getElem_ofFn])), ?_⟩
      have h1 : PiNat.wordWeight r w ≤ rmax ^ (m + 1) := by
        simpa [w] using PiNat.wordWeight_le_pow_sup (fun a ↦ (hr0 a).le) w
      have hw_le : PiNat.wordWeight r w ^ α ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
        calc
          PiNat.wordWeight r w ^ α ≤ (rmax ^ (m + 1)) ^ α :=
            Real.rpow_le_rpow (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) w) h1 hα.le
          _ = (rmax ^ α) ^ (m + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hrmax0.le, mul_comm, Real.rpow_mul hrmax0.le,
              Real.rpow_natCast]
          _ ≤ (rmax ^ α) ^ m := pow_le_pow_of_le_one (Real.rpow_nonneg hrmax0.le α) hrα1.le
            (Nat.le_succ m)
          _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := hm.le
      exact (ENNReal.ofReal_le_ofReal hw_le).trans le_add_self
    · have hd_nt : Metric.ediam (t i) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam i)
      let ρ : ℝ := (Metric.ediam (t i)).toReal
      have hρ0 : 0 < ρ := ENNReal.toReal_pos hd0 hd_nt
      have hρ_half : ρ ≤ 1 / 2 := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam i)
        rwa [ENNReal.toReal_ofReal (by norm_num)] at h
      obtain ⟨k, hball, hw_le, _⟩ :=
        PiNat.exists_wordCylinder_eq_closedBall_weightedSym hr0 hr1 x hρ0
      let w : List A := List.ofFn (fun j : Fin k ↦ x j.val)
      have hk1 : 1 ≤ w.length := by
        by_contra hk0
        have hw_nil : w = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
        have h1 : (1 : ℝ) ≤ 1 / 2 :=
          (by simp [hw_nil] : (1 : ℝ) = PiNat.wordWeight r w).trans_le (hw_le.trans hρ_half)
        norm_num at h1
      have hsub_ball : t i ⊆ PiNat.wordCylinder w := by
        rw [show PiNat.wordCylinder w = Metric.closedBall x ρ from hball.symm]
        intro y hy
        rw [Metric.mem_closedBall, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
        exact ENNReal.toReal_mono hd_nt (Metric.edist_le_ediam_of_mem hy hx)
      have hw_rpow : ENNReal.ofReal (PiNat.wordWeight r w ^ α) ≤
          ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ α := by
        rw [ciSup_pos ⟨x, hx⟩, ← ENNReal.ofReal_toReal hd_nt, ENNReal.ofReal_rpow_of_pos hρ0]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) w) hw_le hα.le)
      exact ⟨w, hk1, hsub_ball, hw_rpow.trans le_self_add⟩
  choose w hw_len hw_sub hw_bound using hcyl
  have hX_cov_I : X ⊆ ⋃ i : I, PiNat.wordCylinder (w i) := fun x hx ↦ by
    rcases mem_iUnion.mp (ht_cov hx) with ⟨i, hxi⟩
    exact mem_iUnion.mpr ⟨⟨i, ⟨x, hxi⟩⟩, hw_sub ⟨i, ⟨x, hxi⟩⟩ hxi⟩
  obtain ⟨J, hJ_cov⟩ := hXclosed.isCompact.elim_finite_subcover
    (fun i : I ↦ PiNat.wordCylinder (w i))
    (fun i ↦ (PiNat.isClopen_wordCylinder (w i)).isOpen) hX_cov_I
  let F : Finset (List A) := J.image w
  refine ⟨F, fun v hv ↦ by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hw_len i,
    fun x hx ↦ ?_, ?_⟩
  · rcases mem_iUnion₂.mp (hJ_cov hx) with ⟨i, hiJ, hxi⟩
    exact mem_biUnion (Finset.mem_image_of_mem w hiJ) hxi
  · have hsum_enn : ENNReal.ofReal (∑ v ∈ F, PiNat.wordWeight r v ^ α) < 1 := by
      let J_nat : Finset ℕ := J.image Subtype.val
      have hterm1 : (∑ i ∈ J, ⨆ _ : (t i.val).Nonempty, Metric.ediam (t i.val) ^ α) <
          ENNReal.ofReal (1 / 4) := by
        rw [← Finset.sum_image (f := fun n : ℕ ↦ ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ α)
          fun _ _ _ _ h ↦ Subtype.ext h]
        exact (sum_le_tsum J_nat).trans_lt ht_sum
      have hterm2 : (∑ i ∈ J, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i.val)) ≤
          ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_image (f := fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)
          fun _ _ _ _ h ↦ Subtype.ext h, ← Finset.mul_sum]
        linarith [sum_finset_geom_half_le_two J_nat]
      calc
        ENNReal.ofReal (∑ v ∈ F, PiNat.wordWeight r v ^ α)
            ≤ ∑ i ∈ J, ENNReal.ofReal (PiNat.wordWeight r (w i) ^ α) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            Real.rpow_nonneg (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) α]
          exact ENNReal.ofReal_le_ofReal (Finset.sum_image_le_of_nonneg fun _ _ ↦
            Real.rpow_nonneg (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) α)
        _ ≤ (∑ i ∈ J, ⨆ _ : (t i.val).Nonempty, Metric.ediam (t i.val) ^ α) +
              ∑ i ∈ J, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i.val) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ hw_bound i
        _ < ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) :=
          ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hterm2) hterm1 hterm2
        _ = ENNReal.ofReal (3 / 4) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
        _ < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    rw [← ENNReal.ofReal_one] at hsum_enn
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hsum_enn

private def concatTupleWords {A : Type*} {F : Finset (List A)} :
    ∀ k : ℕ, (Fin k → F) → List A
  | 0, _ => []
  | k + 1, t => (t 0).val ++ concatTupleWords k (fun j ↦ t j.succ)

private lemma wordWeight_concatTupleWords_rpow {A : Type*} {r : A → ℝ} (hr0 : ∀ a, 0 ≤ r a)
    {F : Finset (List A)} (α : ℝ) :
    ∀ (k : ℕ) (t : Fin k → F),
      PiNat.wordWeight r (concatTupleWords k t) ^ α =
        ∏ j : Fin k, PiNat.wordWeight r (t j).val ^ α
  | 0, _ => by simp [concatTupleWords]
  | k + 1, t => by
    simp only [concatTupleWords, PiNat.wordWeight_append,
      Real.mul_rpow (PiNat.wordWeight_nonneg hr0 _) (PiNat.wordWeight_nonneg hr0 _),
      Fin.prod_univ_succ, wordWeight_concatTupleWords_rpow hr0 α k]

private lemma concatTupleWords_snoc {A : Type*} {F : Finset (List A)} :
    ∀ (k : ℕ) (t : Fin k → F) (v : F),
      concatTupleWords (k + 1) (Fin.snoc (α := fun _ ↦ F) t v) = concatTupleWords k t ++ v.val
  | 0, t, v => by
    change (Fin.snoc (α := fun _ ↦ F) t v (Fin.last 0)).val ++ [] = [] ++ v.val
    rw [Fin.snoc_last]; simp
  | k + 1, t, v => by
    have hsucc : (fun j : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ F) t v j.succ) =
        Fin.snoc (α := fun _ ↦ F) (fun j ↦ t j.succ) v := by
      ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    change (Fin.snoc (α := fun _ ↦ F) t v ((0 : Fin (k + 1)).castSucc)).val ++
      concatTupleWords (k + 1) (fun j ↦ Fin.snoc (α := fun _ ↦ F) t v j.succ) =
      ((t 0).val ++ concatTupleWords k (fun j ↦ t j.succ)) ++ v.val
    rw [Fin.snoc_castSucc, hsucc, concatTupleWords_snoc k, List.append_assoc]

private lemma length_concatTupleWords_bounds {A : Type*} {F : Finset (List A)} {M : ℕ}
    (hlen1 : ∀ v ∈ F, 1 ≤ v.length) (hlenM : ∀ v ∈ F, v.length ≤ M) :
    ∀ (k : ℕ) (t : Fin k → F),
      k ≤ (concatTupleWords k t).length ∧ (concatTupleWords k t).length ≤ k * M
  | 0, _ => by simp [concatTupleWords]
  | k + 1, t => by
    simp only [concatTupleWords, List.length_append, Nat.succ_mul]
    have h0a := hlen1 (t 0).val (t 0).property
    have h0b := hlenM (t 0).val (t 0).property
    obtain ⟨h1, h2⟩ := length_concatTupleWords_bounds hlen1 hlenM k (fun j ↦ t j.succ)
    exact ⟨by omega, by omega⟩

private lemma weightedPrefixSum_le_of_wordCylinder_cover
    {A : Type*} [Fintype A] [Nonempty A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {X : Set (ℕ → A)} (hXne : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X)
    {α : ℝ} (hα : 0 < α) {F : Finset (List A)}
    (hF_len : ∀ v ∈ F, 1 ≤ v.length) (hF_cov : X ⊆ ⋃ v ∈ F, PiNat.wordCylinder v)
    (hF_sum : (∑ v ∈ F, PiNat.wordWeight r v ^ α) < 1) :
    ∃ (M : ℕ) (C θ : ℝ), 1 ≤ M ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ n : ℕ, 1 ≤ n → weightedPrefixSum r X α n ≤ C * θ ^ (n / M) := by
  classical
  have ⟨x₀, hx₀⟩ := hXne
  rcases mem_iUnion₂.mp (hF_cov hx₀) with ⟨v₀, hv₀F, _⟩
  let M : ℕ := F.sup List.length
  have hM_ge : 1 ≤ M := (hF_len v₀ hv₀F).trans (Finset.le_sup (f := List.length) hv₀F)
  have hF_leM : ∀ v ∈ F, v.length ≤ M := fun v hv ↦ Finset.le_sup (f := List.length) hv
  let θ : ℝ := ∑ v ∈ F, PiNat.wordWeight r v ^ α
  have hθ0 : 0 < θ := Finset.sum_pos
    (fun v _ ↦ Real.rpow_pos_of_pos (PiNat.wordWeight_pos hr0 v) α) ⟨v₀, hv₀F⟩
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hr0 a
  have hrmin1 : rmin < 1 :=
    (Finset.inf'_lt_iff _).mpr ⟨Classical.arbitrary A, Finset.mem_univ _, hr1 _⟩
  let C₀ : ℝ := (rmin ^ M)⁻¹ ^ α
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (inv_pos.mpr (pow_pos hrmin0 M)) α
  let C : ℝ := C₀ * (1 - θ)⁻¹
  have hcov_sub : ∀ y : X, ∃ v : F, y.val ∈ PiNat.wordCylinder v.val := fun y ↦ by
    rcases mem_iUnion₂.mp (hF_cov y.property) with ⟨v, hvF, hyv⟩; exact ⟨⟨v, hvF⟩, hyv⟩
  choose peelWord hpeelWord using hcov_sub
  let peelNext : X → X := fun y ↦
    ⟨shift (peelWord y).val.length y.val, mapsTo_shift_of_mapsTo_one hinv _ y.property⟩
  have hpeel_eq : ∀ y : X, PiNat.prependWord (peelWord y).val (peelNext y).val = y.val := fun y ↦
    PiNat.prependWord_eq_self (PiNat.mem_wordCylinder_iff.mp (hpeelWord y))
  let wordSeq : X → (k : ℕ) → (Fin k → F) := fun y k j ↦ peelWord (peelNext^[j.val] y)
  have hiter_eq : ∀ (k : ℕ) (y : X),
      PiNat.prependWord (concatTupleWords k (wordSeq y k)) (peelNext^[k] y).val = y.val := by
    intro k; induction k with
    | zero => intro y; simp [concatTupleWords]
    | succ k ih =>
      intro y
      have hshift_seq : (fun j : Fin k ↦ wordSeq y (k + 1) j.succ) = wordSeq (peelNext y) k := by
        ext j; simp [wordSeq, Function.iterate_succ_apply]
      calc
        PiNat.prependWord (concatTupleWords (k + 1) (wordSeq y (k + 1))) (peelNext^[k + 1] y).val
            = PiNat.prependWord (peelWord y).val
                (PiNat.prependWord (concatTupleWords k (wordSeq (peelNext y) k))
                  (peelNext^[k] (peelNext y)).val) := by
          simp only [concatTupleWords, hshift_seq, PiNat.prependWord_append,
            Function.iterate_succ_apply]; rfl
        _ = PiNat.prependWord (peelWord y).val (peelNext y).val := by rw [ih (peelNext y)]
        _ = y.val := hpeel_eq y
  refine ⟨M, C, θ, hM_ge, mul_pos hC₀_pos (inv_pos.mpr (sub_pos.mpr hF_sum)), hθ0, hF_sum,
    fun n hn ↦ ?_⟩
  choose x_of hx_of using fun u : prefixBlocks X n ↦ mem_prefixBlocks_iff.mp u.property
  let y_of : prefixBlocks X n → X := fun u ↦ ⟨x_of u, (hx_of u).1⟩
  have hex_k : ∀ u : prefixBlocks X n,
      ∃ k : ℕ, n ≤ (concatTupleWords k (wordSeq (y_of u) k)).length := fun u ↦
    ⟨n, (length_concatTupleWords_bounds hF_len hF_leM n _).1⟩
  let k_of : prefixBlocks X n → ℕ := fun u ↦ Nat.find (hex_k u)
  have hk_spec : ∀ u : prefixBlocks X n,
      n ≤ (concatTupleWords (k_of u) (wordSeq (y_of u) (k_of u))).length :=
    fun u ↦ Nat.find_spec (hex_k u)
  have hk_pos : ∀ u : prefixBlocks X n, 1 ≤ k_of u := fun u ↦ by
    by_contra hk0
    have h0 : k_of u = 0 := by omega
    have h := hk_spec u; revert h; rw [h0]; simp [concatTupleWords]; omega
  have hk_div : ∀ u : prefixBlocks X n, n / M ≤ k_of u := fun u ↦
    Nat.le_of_mul_le_mul_right
      ((Nat.div_mul_le_self n M).trans
        ((hk_spec u).trans (length_concatTupleWords_bounds hF_len hF_leM (k_of u) _).2))
      (Nat.pos_of_ne_zero (by omega))
  have hk_le_n : ∀ u : prefixBlocks X n, k_of u ≤ n := fun u ↦ by
    have h1 := hk_pos u
    have hlt : (concatTupleWords (k_of u - 1) (wordSeq (y_of u) (k_of u - 1))).length < n :=
      Nat.lt_of_not_ge (Nat.find_min (hex_k u) (Nat.sub_one_lt_of_lt h1))
    have hge := (length_concatTupleWords_bounds hF_len hF_leM (k_of u - 1)
      (wordSeq (y_of u) (k_of u - 1))).1
    omega
  have hlen_lt : ∀ u : prefixBlocks X n,
      (concatTupleWords (k_of u) (wordSeq (y_of u) (k_of u))).length ≤ n + M := fun u ↦ by
    have hk1 := hk_pos u
    let km := k_of u - 1
    have hk_eq : k_of u = km + 1 := (Nat.sub_add_cancel hk1).symm
    have hlt : (concatTupleWords km (wordSeq (y_of u) km)).length < n :=
      Nat.lt_of_not_ge (Nat.find_min (hex_k u) (Nat.sub_one_lt_of_lt hk1))
    have hsnoc : wordSeq (y_of u) (km + 1) =
        Fin.snoc (α := fun _ ↦ F) (wordSeq (y_of u) km) (peelWord (peelNext^[km] (y_of u))) := by
      ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;> simp [wordSeq]
    have hcongr : concatTupleWords (k_of u) (wordSeq (y_of u) (k_of u)) =
        concatTupleWords (km + 1) (wordSeq (y_of u) (km + 1)) := by rw [hk_eq]
    have hv_le := hF_leM _ (peelWord (peelNext^[km] (y_of u))).property
    rw [hcongr, hsnoc, concatTupleWords_snoc, List.length_append]; omega
  let Idx := {k : ℕ // k ∈ Finset.Icc (n / M) n}
  let Tgt := Σ k : Idx, (Fin k.val → F)
  let code : prefixBlocks X n → Tgt := fun u ↦
    ⟨⟨k_of u, Finset.mem_Icc.mpr ⟨hk_div u, hk_le_n u⟩⟩, wordSeq (y_of u) (k_of u)⟩
  have hu_eq_take : ∀ u : prefixBlocks X n,
      List.ofFn u.val = (concatTupleWords (k_of u) (wordSeq (y_of u) (k_of u))).take n := fun u ↦ by
    set W := concatTupleWords (k_of u) (wordSeq (y_of u) (k_of u))
    have hW_len : n ≤ W.length := hk_spec u
    have hy_mem : (y_of u).val ∈ PiNat.wordCylinder W := by
      rw [← hiter_eq (k_of u) (y_of u)]; exact PiNat.prependWord_mem_wordCylinder W _
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_take, Nat.min_eq_left hW_len])
      fun i hi1 _ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_take]
    have hi_n : i < n := by simpa using hi1
    have hux : u.val ⟨i, hi_n⟩ = (y_of u).val i := (congrFun (hx_of u).2 ⟨i, hi_n⟩).symm
    rw [hux, PiNat.mem_wordCylinder_iff.mp hy_mem i (lt_of_lt_of_le hi_n hW_len)]
  have hcode_inj : Function.Injective code := fun u₁ u₂ h ↦ by
    have hW_eq : concatTupleWords (code u₁).1.val (code u₁).2 =
        concatTupleWords (code u₂).1.val (code u₂).2 := by rw [h]
    have hlist : List.ofFn u₁.val = List.ofFn u₂.val := by rw [hu_eq_take u₁, hu_eq_take u₂, hW_eq]
    exact Subtype.ext (funext fun i ↦ by simpa using congrArg (fun l : List A ↦ l[i.val]?) hlist)
  have hweight_le : ∀ u : prefixBlocks X n,
      PiNat.wordWeight r (List.ofFn u.val) ^ α ≤
        C₀ * ∏ j : Fin (code u).1.val, PiNat.wordWeight r ((code u).2 j).val ^ α := fun u ↦ by
    set W := concatTupleWords (k_of u) (wordSeq (y_of u) (k_of u))
    have hsplit : W = List.ofFn u.val ++ W.drop n := by rw [hu_eq_take u, List.take_append_drop]
    have hdrop_len : (W.drop n).length ≤ M := by
      have h1 : W.length ≤ n + M := hlen_lt u
      rw [List.length_drop]; omega
    have hdrop_ge : rmin ^ M ≤ PiNat.wordWeight r (W.drop n) :=
      (pow_le_pow_of_le_one hrmin0.le hrmin1.le hdrop_len).trans
        (PiNat.pow_inf_le_wordWeight (fun a ↦ (hr0 a).le) (W.drop n))
    have hw_le : PiNat.wordWeight r (List.ofFn u.val) ≤ (rmin ^ M)⁻¹ * PiNat.wordWeight r W := by
      refine (le_inv_mul_iff₀' (pow_pos hrmin0 M)).mpr ?_
      calc
        PiNat.wordWeight r (List.ofFn u.val) * rmin ^ M
            ≤ PiNat.wordWeight r (List.ofFn u.val) * PiNat.wordWeight r (W.drop n) :=
          mul_le_mul_of_nonneg_left hdrop_ge (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _)
        _ = PiNat.wordWeight r W := by conv_rhs => rw [hsplit, PiNat.wordWeight_append]
    calc
      PiNat.wordWeight r (List.ofFn u.val) ^ α ≤ ((rmin ^ M)⁻¹ * PiNat.wordWeight r W) ^ α :=
        Real.rpow_le_rpow (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) hw_le hα.le
      _ = C₀ * PiNat.wordWeight r W ^ α :=
        Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hrmin0.le M))
          (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) W)
      _ = C₀ * ∏ j : Fin (code u).1.val, PiNat.wordWeight r ((code u).2 j).val ^ α := by
        rw [wordWeight_concatTupleWords_rpow (fun a ↦ (hr0 a).le) α]
  rw [weightedPrefixSum_eq_sum_subtype]
  calc
    (∑ u : prefixBlocks X n, PiNat.wordWeight r (List.ofFn u.val) ^ α)
        ≤ ∑ u : prefixBlocks X n,
            C₀ * ∏ j : Fin (code u).1.val, PiNat.wordWeight r ((code u).2 j).val ^ α :=
      Finset.sum_le_sum fun u _ ↦ hweight_le u
    _ = C₀ * ∑ z ∈ Finset.univ.image code,
          ∏ j : Fin z.1.val, PiNat.wordWeight r (z.2 j).val ^ α := by
      rw [← Finset.mul_sum, ← Finset.sum_image
        (f := fun z : Tgt ↦ ∏ j : Fin z.1.val, PiNat.wordWeight r (z.2 j).val ^ α)
        fun _ _ _ _ h ↦ hcode_inj h]
    _ ≤ C₀ * ∑ z : Tgt, ∏ j : Fin z.1.val, PiNat.wordWeight r (z.2 j).val ^ α :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦
          Finset.prod_nonneg fun j _ ↦
            Real.rpow_nonneg (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) α) hC₀_pos.le
    _ = C₀ * ∑ k ∈ Finset.Icc (n / M) n, θ ^ k := by
      congr 1; rw [Fintype.sum_sigma]
      simp_rw [sum_pi_prod_eq_pow (fun v : F ↦ PiNat.wordWeight r v.val ^ α)]
      have hθ_coe : (∑ v : F, PiNat.wordWeight r v.val ^ α) = θ :=
        Finset.sum_coe_sort F (fun v ↦ PiNat.wordWeight r v ^ α)
      simp_rw [hθ_coe]
      exact Finset.sum_coe_sort (Finset.Icc (n / M) n) (fun k ↦ θ ^ k)
    _ ≤ C * θ ^ (n / M) := by
      calc
        C₀ * ∑ k ∈ Finset.Icc (n / M) n, θ ^ k
            ≤ C₀ * ((1 - θ)⁻¹ * θ ^ (n / M)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le hθ0.le hF_sum (n / M) n) hC₀_pos.le
        _ = C * θ ^ (n / M) := by rw [mul_assoc]

/-- **Bowen--Barreira Hausdorff dimension theorem for weighted one-sided subshifts**: over a finite
discrete alphabet `A` with contraction weights `0 < r a < 1`, every closed `shift 1`-invariant
configuration set `X ⊆ ℕ → A` satisfies
`dimH X = ENNReal.ofReal (weightedSubshiftDim r X)` in `PiNat.weightedSymMetricSpace r hr0 hr1`. -/
theorem dimH_weightedSym_eq_weightedSubshiftDim
    {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {X : Set (ℕ → A)} (hXclosed : IsClosed X) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    @dimH (ℕ → A) (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace X =
      ENNReal.ofReal (weightedSubshiftDim r X) := by
  classical
  let _ : MetricSpace (ℕ → A) := PiNat.weightedSymMetricSpace r hr0 hr1
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A)
  have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  have ⟨x₀, hx₀⟩ := hXne
  rcases subsingleton_or_nontrivial A with hsubA | hntA
  · have hXsub : X.Subsingleton := fun x _ y _ ↦ funext fun n ↦ Subsingleton.elim (x n) (y n)
    have hP0 : weightedSubshiftPressure r X 0 = 0 := by
      rw [weightedSubshiftPressure_of_nonempty hXne]
      have h1 : ∀ n : ℕ, wordComplexity X (n + 1) = 1 := fun n ↦ by
        have hu : Unique (prefixBlocks X (n + 1)) :=
          ⟨⟨⟨fun i ↦ x₀ i.val, mem_prefixBlocks_iff.mpr ⟨x₀, hx₀, rfl⟩⟩⟩,
            fun u ↦ Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
        rw [wordComplexity_def, Nat.card_unique]
      have himg : ((fun n : ℕ ↦
          Real.log (weightedPrefixSum r X 0 (n + 1)) / ((n : ℝ) + 1)) '' Set.univ) = {0} := by
        ext y; simp [h1]
      rw [himg, csInf_singleton]
    rw [dimH_subsingleton hXsub,
      (weightedSubshiftDim_eq_zero_iff_pressure_zero hr0 hr1 hXne).mpr hP0, ENNReal.ofReal_zero]
  have _ : Nonempty A := ⟨x₀ 0⟩
  set s := weightedSubshiftDim r X
  have hs0 : 0 ≤ s := weightedSubshiftDim_nonneg hr0 hr1 X
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let t : ℝ≥0 := ⟨s, hs0⟩ + ε
    have hst : s < (t : ℝ) := by change s < s + (ε : ℝ); exact lt_add_of_pos_right s hε
    have hPt_neg : weightedSubshiftPressure r X (t : ℝ) < 0 := by
      have h := strictAnti_weightedSubshiftPressure hr0 hr1 hXne hst
      rwa [weightedSubshiftPressure_weightedSubshiftDim hr0 hr1 hXne] at h
    have hev_le1 : ∀ᶠ n : ℕ in atTop, weightedPrefixSum r X (t : ℝ) n ≤ 1 := by
      have hev := (tendsto_log_weightedPrefixSum_div hr0 hXne hinv (t : ℝ)).eventually
        (gt_mem_nhds hPt_neg)
      refine (hev.and (eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hlog_neg : Real.log (weightedPrefixSum r X (t : ℝ) n) < 0 :=
        ((div_lt_iff₀ hn_pos).mp (by simpa using hn_lt)).trans_eq (zero_mul _)
      exact le_of_not_gt fun hgt1 ↦ hlog_neg.not_ge (Real.log_nonneg hgt1.le)
    set rmax := Finset.univ.sup' Finset.univ_nonempty r
    have hrmax0 : 0 < rmax := (hr0 (x₀ 0)).trans_le (Finset.le_sup' r (Finset.mem_univ _))
    have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff _).mpr fun a _ ↦ hr1 a
    have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (rmax ^ n)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0.le hrmax1)
    have hdiam : ∀ (n : ℕ) (w : prefixBlocks X n),
        Metric.ediam (PiNat.wordCylinder (List.ofFn w.val)) ≤ ENNReal.ofReal (rmax ^ n) :=
      fun _ w ↦ by
        rw [PiNat.ediam_wordCylinder_weightedSym hr0 hr1]
        exact ENNReal.ofReal_le_ofReal
          (by simpa using PiNat.wordWeight_le_pow_sup (fun a ↦ (hr0 a).le) (List.ofFn w.val))
    have hcov : ∀ n : ℕ, X ⊆ ⋃ w : prefixBlocks X n, PiNat.wordCylinder (List.ofFn w.val) :=
      fun n x hx ↦ mem_iUnion.mpr ⟨⟨fun i : Fin n ↦ x i.val, mem_prefixBlocks_iff.mpr ⟨x, hx, rfl⟩⟩,
        PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by simp only [List.getElem_ofFn]⟩
    have hH_le : μH[(t : ℝ)] X ≤ 1 := by
      have hle := Measure.hausdorffMeasure_le_liminf_sum (t : ℝ) X
        (fun n ↦ ENNReal.ofReal (rmax ^ n)) hr_tend
        (fun n (w : prefixBlocks X n) ↦ PiNat.wordCylinder (List.ofFn w.val))
        (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
      have hsum_eq : ∀ n : ℕ, (∑ w : prefixBlocks X n,
          Metric.ediam (PiNat.wordCylinder (List.ofFn w.val)) ^ (t : ℝ)) =
          ENNReal.ofReal (weightedPrefixSum r X (t : ℝ) n) := fun n ↦ by
        rw [weightedPrefixSum_eq_sum_subtype, ENNReal.ofReal_sum_of_nonneg fun w _ ↦
          Real.rpow_nonneg (PiNat.wordWeight_nonneg (fun a ↦ (hr0 a).le) _) _]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [PiNat.ediam_wordCylinder_weightedSym hr0 hr1,
          ENNReal.ofReal_rpow_of_pos (PiNat.wordWeight_pos hr0 _)]
      simp_rw [hsum_eq] at hle
      exact hle.trans ((liminf_le_liminf (hev_le1.mono fun n hn ↦
        ENNReal.ofReal_le_ofReal hn : _)).trans_eq (by simp [liminf_const]))
    rw [ENNReal.ofReal_eq_coe_nnreal hs0, ← ENNReal.coe_add]
    exact dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hH_le)
  · rcases hs0.eq_or_lt with h0 | hs_pos
    · simp [← h0]
    · by_contra hlt; push Not at hlt
      let d₀ : ℝ := (dimH X).toReal
      have hd₀_lt : d₀ < s := by
        have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        rwa [ENNReal.toReal_ofReal hs0] at h
      let α : ℝ := (d₀ + s) / 2
      have hα_pos : 0 < α := by have _ : 0 ≤ d₀ := ENNReal.toReal_nonneg; dsimp only [α]; linarith
      have hα_lt_s : α < s := by dsimp only [α]; linarith
      have hdim_lt : dimH X < ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_toReal (ne_top_of_lt hlt)]
        exact (ENNReal.ofReal_lt_ofReal_iff hα_pos).mpr (by dsimp only [α, d₀]; linarith)
      have hH0 : μH[α] X = 0 := by
        simpa [Real.coe_toNNReal α hα_pos.le] using
          hausdorffMeasure_of_dimH_lt (d := Real.toNNReal α) hdim_lt
      have hscale : (⨅ (t : ℕ → Set (ℕ → A)) (_ : X ⊆ ⋃ n, t n)
          (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 2)),
          ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ α) < ENNReal.ofReal (1 / 4) := by
        refine (le_trans ?_ hH0.le).trans_lt (ENNReal.ofReal_pos.mpr (by norm_num))
        rw [Measure.hausdorffMeasure_apply]
        exact le_iSup₂ (f := fun (ρ : ℝ≥0∞) (_ : 0 < ρ) ↦
          ⨅ (t : ℕ → Set (ℕ → A)) (_ : X ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ ρ),
            ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ α)
          (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.mpr (by norm_num))
      rcases iInf_lt_iff.mp hscale with ⟨t, hscale⟩
      rcases iInf_lt_iff.mp hscale with ⟨ht_cov, hscale⟩
      rcases iInf_lt_iff.mp hscale with ⟨ht_diam, ht_sum⟩
      obtain ⟨F, hF_len, hF_cov, hF_sum⟩ :=
        exists_finite_wordCylinder_cover_lt_one hr0 hr1 hXclosed hα_pos t ht_cov ht_diam ht_sum
      obtain ⟨M, C, θ, hM1, hC0, hθ0, hθ1, hZ_le⟩ :=
        weightedPrefixSum_le_of_wordCylinder_cover hr0 hr1 hXne hinv hα_pos hF_len hF_cov hF_sum
      obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC0) hθ1
      let n : ℕ := (q + 1) * M
      have hn1 : 1 ≤ n := Nat.mul_le_mul (Nat.le_add_left 1 q) hM1
      have h1_le : 1 ≤ weightedPrefixSum r X α n :=
        (one_le_weightedPrefixSum_weightedSubshiftDim hr0 hr1 hXne n).trans
          (weightedPrefixSum_anti_exp hr0 (fun a ↦ (hr1 a).le) X hα_lt_s.le n)
      have hlt1 : C * θ ^ (q + 1) < 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ q))
          hC0.le).trans_lt ((mul_lt_mul_of_pos_left hq hC0).trans_eq (mul_inv_cancel₀ hC0.ne'))
      have hle_n := hZ_le n hn1
      rw [Nat.mul_div_cancel (q + 1) (by omega)] at hle_n; linarith

/-- **`Subshift` Hausdorff dimension formula**: for any one-sided subshift `X : Subshift A ℕ` over
a finite discrete alphabet with contraction weights `0 < r a < 1`,
`dimH (X : Set (ℕ → A)) = ENNReal.ofReal (weightedSubshiftDim r X)` in
`PiNat.weightedSymMetricSpace r hr0 hr1`. -/
theorem Subshift.dimH_weightedSym_eq
    {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1) (X : Subshift A ℕ) :
    @dimH (ℕ → A) (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace (X : Set (ℕ → A)) =
      ENNReal.ofReal (weightedSubshiftDim r (X : Set (ℕ → A))) :=
  dimH_weightedSym_eq_weightedSubshiftDim hr0 hr1 X.isClosed (X.mapsTo 1)

/-- **Bi-Lipschitz geometric coding dimension theorem**: if `f : (ℕ → A) → E` into a metric space
`E` is bi-Lipschitz on a closed `shift 1`-invariant set `X ⊆ ℕ → A` with respect to
`PiNat.weightedSymDist r` (`c₁ > 0`, `c₂ ≥ 0`), then
`dimH (f '' X) = ENNReal.ofReal (weightedSubshiftDim r X)`. -/
theorem dimH_image_eq_weightedSubshiftDim_of_biLipschitz
    {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] {E : Type*} [MetricSpace E]
    {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (hr1 : ∀ a, r a < 1)
    {X : Set (ℕ → A)} (hXclosed : IsClosed X) (hinv : MapsTo (shift (1 : ℕ)) X X)
    {f : (ℕ → A) → E} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hbi : ∀ x ∈ X, ∀ y ∈ X,
      c₁ * PiNat.weightedSymDist r x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ c₂ * PiNat.weightedSymDist r x y) :
    dimH (f '' X) = ENNReal.ofReal (weightedSubshiftDim r X) := by
  classical
  let _ : MetricSpace (ℕ → A) := PiNat.weightedSymMetricSpace r hr0 hr1
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  rw [← dimH_weightedSym_eq_weightedSubshiftDim hr0 hr1 hXclosed hinv]
  refine le_antisymm ?_ ?_
  · have hlip : LipschitzOnWith ⟨c₂, hc₂⟩ f X :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        change dist (f x) (f y) ≤ c₂ * dist x y
        simpa [PiNat.weightedSymMetricSpace_dist_eq] using (hbi x hx y hy).2
    exact hlip.dimH_image_le
  · have ⟨x₀, _⟩ := hXne
    have hinj : InjOn f X := fun x hx y hy hxy ↦ by
      have h0 : c₁ * PiNat.weightedSymDist r x y ≤ 0 := by simpa [hxy] using (hbi x hx y hy).1
      exact (PiNat.weightedSymDist_eq_zero_iff hr0).mp
        (le_antisymm (nonpos_of_mul_nonpos_right h0 hc₁)
          (PiNat.weightedSymDist_nonneg (fun a ↦ (hr0 a).le) x y))
    let g : E → (ℕ → A) := fun z ↦ if hz : z ∈ f '' X then Classical.choose hz else x₀
    have hg_apply : ∀ x ∈ X, g (f x) = x := fun x hx ↦ by
      have hz : f x ∈ f '' X := mem_image_of_mem f hx
      have hspec := Classical.choose_spec hz
      exact (dite_eq_left hz).trans (hinj hspec.1 hx hspec.2)
    have hg_img : g '' (f '' X) = X := by
      ext x; simp only [mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [hg_apply y hy] at hyx; exact hyx ▸ hy,
        fun hx ↦ ⟨x, hx, hg_apply x hx⟩⟩
    have hglip : LipschitzOnWith ⟨c₁⁻¹, inv_nonneg.mpr hc₁.le⟩ g (f '' X) :=
      LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
        change dist (g z₁) (g z₂) ≤ c₁⁻¹ * dist z₁ z₂
        rcases hz₁ with ⟨x₁, hx₁, rfl⟩
        rcases hz₂ with ⟨x₂, hx₂, rfl⟩
        rw [hg_apply x₁ hx₁, hg_apply x₂ hx₂, PiNat.weightedSymMetricSpace_dist_eq]
        exact (le_inv_mul_iff₀ hc₁).mpr (hbi x₁ hx₁ x₂ hx₂).1
    simpa [hg_img] using hglip.dimH_image_le

end BowenBarreiraDimension

/-! ### 4. Full-shift Moran--Hutchinson equation and homogeneous closed form -/

section FullShiftFormulas

variable {A : Type*} [Fintype A]

/-- On the full shift `Set.univ : Set (ℕ → A)` over a nonempty finite alphabet with `0 < r a`,
`weightedSubshiftPressure r Set.univ s = Real.log (∑ a : A, r a ^ s)`. -/
@[simp]
theorem weightedSubshiftPressure_univ [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a) (s : ℝ) :
    weightedSubshiftPressure r (Set.univ : Set (ℕ → A)) s = Real.log (∑ a : A, r a ^ s) := by
  have hne : (Set.univ : Set (ℕ → A)).Nonempty := ⟨fun _ ↦ Classical.arbitrary A, mem_univ _⟩
  rw [weightedSubshiftPressure_of_nonempty hne]
  have himg : ((fun n : ℕ ↦
      Real.log (weightedPrefixSum r (Set.univ : Set (ℕ → A)) s (n + 1)) / ((n : ℝ) + 1)) ''
        Set.univ) = {Real.log (∑ a : A, r a ^ s)} := by
    ext y; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hy ↦ ⟨0, ?_⟩⟩
    · rw [← hn, weightedPrefixSum_univ (fun a ↦ (hr0 a).le), Real.log_pow, Nat.cast_add,
        Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
    · rw [hy, weightedPrefixSum_univ (fun a ↦ (hr0 a).le), zero_add, pow_one, Nat.cast_zero,
        zero_add, div_one]
  rw [himg, csInf_singleton]

/-- **Moran--Hutchinson identity on the full shift**: for `[Nonempty A]` and `0 < r a < 1`,
`∑ a : A, r a ^ (weightedSubshiftDim r Set.univ) = 1`. -/
@[simp]
theorem sum_rpow_weightedSubshiftDim_univ [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) :
    (∑ a : A, r a ^ weightedSubshiftDim r (Set.univ : Set (ℕ → A))) = 1 := by
  have hne : (Set.univ : Set (ℕ → A)).Nonempty := ⟨fun _ ↦ Classical.arbitrary A, mem_univ _⟩
  have h0 := weightedSubshiftPressure_weightedSubshiftDim hr0 hr1 hne
  rw [weightedSubshiftPressure_univ hr0] at h0
  have hsum_pos : 0 < ∑ a : A, r a ^ weightedSubshiftDim r (Set.univ : Set (ℕ → A)) :=
    Finset.sum_pos (fun a _ ↦ Real.rpow_pos_of_pos (hr0 a) _) Finset.univ_nonempty
  have hexp := congrArg Real.exp h0
  rwa [Real.exp_log hsum_pos, Real.exp_zero] at hexp

/-- **Moran--Hutchinson characterization of full-shift dimension**: for `[Nonempty A]` (in
particular when `[Nontrivial A]`) and `0 < r a < 1`, `weightedSubshiftDim r Set.univ = s` iff
`∑ a : A, r a ^ s = 1`. -/
theorem weightedSubshiftDim_univ [Nonempty A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) {s : ℝ} :
    weightedSubshiftDim r (Set.univ : Set (ℕ → A)) = s ↔ (∑ a : A, r a ^ s) = 1 := by
  have hne : (Set.univ : Set (ℕ → A)).Nonempty := ⟨fun _ ↦ Classical.arbitrary A, mem_univ _⟩
  refine ⟨fun h ↦ h ▸ sum_rpow_weightedSubshiftDim_univ hr0 hr1, fun hsum ↦ ?_⟩
  refine (eq_weightedSubshiftDim_of_pressure_eq_zero hr0 hr1 hne ?_).symm
  rw [weightedSubshiftPressure_univ hr0, hsum, Real.log_one]

/-- Over `[Nontrivial A]` with `0 < r a < 1`, `0 < weightedSubshiftDim r Set.univ`. -/
theorem weightedSubshiftDim_univ_pos [Nontrivial A] {r : A → ℝ} (hr0 : ∀ a, 0 < r a)
    (hr1 : ∀ a, r a < 1) : 0 < weightedSubshiftDim r (Set.univ : Set (ℕ → A)) := by
  have hne : (Set.univ : Set (ℕ → A)).Nonempty := ⟨fun _ ↦ Classical.arbitrary A, mem_univ _⟩
  have hcard : (1 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.one_lt_card
  have hP0 : 0 < weightedSubshiftPressure r (Set.univ : Set (ℕ → A)) 0 := by
    rw [weightedSubshiftPressure_univ hr0]; simpa using Real.log_pos hcard
  have hPs := weightedSubshiftPressure_weightedSubshiftDim hr0 hr1 hne
  by_contra hle; push Not at hle
  linarith [le_antisymm hle (weightedSubshiftDim_nonneg hr0 hr1 _) ▸ hPs]

/-- Closed-form dimension of `Set.univ` for constant weight `r = fun _ ↦ ρ` (`0 < ρ < 1`). -/
@[simp]
theorem weightedSubshiftDim_const_univ [Nonempty A] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    weightedSubshiftDim (fun _ : A ↦ ρ) (Set.univ : Set (ℕ → A)) =
      Real.log (Fintype.card A) / (-Real.log ρ) := by
  rw [weightedSubshiftDim_univ (fun _ ↦ hρ0) (fun _ ↦ hρ1)]
  have hlog_ne : Real.log ρ ≠ 0 := (Real.log_neg hρ0 hρ1).ne
  have hcard_pos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.rpow_def_of_pos hρ0, show Real.log ρ * (Real.log (Fintype.card A) / (-Real.log ρ)) =
    -Real.log (Fintype.card A) by field_simp [hlog_ne],
    Real.exp_neg, Real.exp_log hcard_pos, mul_inv_cancel₀ hcard_pos.ne']

end FullShiftFormulas

/-! ### 5. Concrete `[Nontrivial]` positive and zero dimension witnesses on `ℕ → Bool` -/

section ConcreteWitnesses

/-- **Positive-dimension witness on `ℕ → Bool`** for `0 < r b < 1`. -/
theorem weightedSubshiftDim_univ_bool_pos {r : Bool → ℝ} (hr0 : ∀ b, 0 < r b)
    (hr1 : ∀ b, r b < 1) : 0 < weightedSubshiftDim r (Set.univ : Set (ℕ → Bool)) :=
  weightedSubshiftDim_univ_pos hr0 hr1

/-- **Positive Hausdorff dimension witness on `ℕ → Bool`** in `PiNat.weightedSymMetricSpace`. -/
theorem dimH_weightedSym_univ_bool_pos {r : Bool → ℝ} (hr0 : ∀ b, 0 < r b) (hr1 : ∀ b, r b < 1) :
    0 < @dimH (ℕ → Bool) (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace Set.univ := by
  rw [dimH_weightedSym_eq_weightedSubshiftDim hr0 hr1 isClosed_univ (mapsTo_univ _ _)]
  exact ENNReal.ofReal_pos.mpr (weightedSubshiftDim_univ_bool_pos hr0 hr1)

/-- Under the uniform weight `r = fun _ ↦ 2⁻¹` on `Bool`, `weightedSubshiftDim` of `Set.univ`
equals `1`. -/
@[simp]
theorem weightedSubshiftDim_half_univ_bool :
    weightedSubshiftDim (fun _ : Bool ↦ (2⁻¹ : ℝ)) (Set.univ : Set (ℕ → Bool)) = 1 := by
  rw [weightedSubshiftDim_const_univ (by norm_num) (by norm_num)]
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp [Real.log_inv, hlog2]

/-- **Zero-dimension witness on `ℕ → Bool`**: for any contraction weights `0 < r b < 1`, the
infinite `sunnySideUpSubshift` has `weightedSubshiftDim r sunnySideUpSubshift = 0`. -/
@[simp]
theorem weightedSubshiftDim_sunnySideUpSubshift {r : Bool → ℝ} (hr0 : ∀ b, 0 < r b)
    (hr1 : ∀ b, r b < 1) :
    weightedSubshiftDim r (sunnySideUpSubshift : Set (ℕ → Bool)) = 0 :=
  (weightedSubshiftDim_eq_zero_iff_coverEntropy_eq_zero hr0 hr1
    ⟨_, const_false_mem_sunnySideUpSubshift⟩ (sunnySideUpSubshift.mapsTo 1)).mpr
    coverEntropy_sunnySideUpSubshift

/-- **Zero Hausdorff dimension witness on `ℕ → Bool`**: for any `0 < r b < 1`,
`sunnySideUpSubshift` has Hausdorff dimension `0` in `PiNat.weightedSymMetricSpace r hr0 hr1`. -/
@[simp]
theorem dimH_weightedSym_sunnySideUpSubshift {r : Bool → ℝ} (hr0 : ∀ b, 0 < r b)
    (hr1 : ∀ b, r b < 1) :
    @dimH (ℕ → Bool) (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace
      (sunnySideUpSubshift : Set (ℕ → Bool)) = 0 := by
  rw [sunnySideUpSubshift.dimH_weightedSym_eq hr0 hr1,
    weightedSubshiftDim_sunnySideUpSubshift hr0 hr1, ENNReal.ofReal_zero]

/-- Non-vacuity and separation witness on `ℕ → Bool`: for every contraction weight `0 < r b < 1`,
there exist nonempty subshifts `X, Y : Subshift Bool ℕ` (`⊥ < X`, `⊥ < Y`) with zero and positive
`weightedSubshiftDim` and Hausdorff dimension respectively. -/
theorem exists_subshift_weightedSubshiftDim_zero_and_pos {r : Bool → ℝ} (hr0 : ∀ b, 0 < r b)
    (hr1 : ∀ b, r b < 1) :
    ∃ X Y : Subshift Bool ℕ, ⊥ < X ∧ ⊥ < Y ∧
      weightedSubshiftDim r (X : Set (ℕ → Bool)) = 0 ∧
      @dimH (ℕ → Bool) (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace
        (X : Set (ℕ → Bool)) = 0 ∧
      0 < weightedSubshiftDim r (Y : Set (ℕ → Bool)) ∧
      0 < @dimH (ℕ → Bool) (PiNat.weightedSymMetricSpace r hr0 hr1).toEMetricSpace
        (Y : Set (ℕ → Bool)) :=
  ⟨sunnySideUpSubshift, ⊤, bot_lt_sunnySideUpSubshift,
    bot_lt_iff_ne_bot.mpr (Subshift.coe_nonempty.mp ⟨fun _ ↦ false, mem_univ _⟩),
    weightedSubshiftDim_sunnySideUpSubshift hr0 hr1, dimH_weightedSym_sunnySideUpSubshift hr0 hr1,
    weightedSubshiftDim_univ_bool_pos hr0 hr1, dimH_weightedSym_univ_bool_pos hr0 hr1⟩

end ConcreteWitnesses

end SymbolicDynamics.FullShift
