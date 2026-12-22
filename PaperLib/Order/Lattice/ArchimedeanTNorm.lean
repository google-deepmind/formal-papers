module

public import PaperLib.Order.Lattice.ContinuousTNorm
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Isomorphisms of Triangular Norms and Classification of Archimedean Continuous T-Norms

This module develops order-isomorphisms between triangular norms on $[0, 1]$, Archimedean
triangular norms `TNorm.IsArchimedean` (characterized by absence of interior idempotents),
conditional strict monotonicity, and the classical representation theorem classifying every
Archimedean continuous triangular norm up to order-isomorphism as either the product t-norm or the
Łukasiewicz t-norm (established under standard Lean axioms).

## Main declarations

- `TNorm.IsIso`, `TNorm.IsIso.refl`, `TNorm.IsIso.symm`, `TNorm.IsIso.trans`,
  `TNorm.IsIso.continuous_iff`, `TNorm.IsIso.isResiduated_iff`, `TNorm.IsIso.isArchimedean_iff`,
  `TNorm.map_resid_of_intertwine`: order-isomorphism of triangular norms on $[0, 1]$ and transport
  of continuity, residuation, and Archimedean structure.
- `TNorm.IsArchimedean`, `TNorm.isArchimedean_iff_lt`, `TNorm.isArchimedean_product`,
  `TNorm.isArchimedean_lukasiewicz`, `TNorm.not_isArchimedean_godel`,
  `TNorm.not_isArchimedean_ordinalGlue`, `TNorm.not_isIso_product_lukasiewicz`: Archimedean
  triangular norms, strict diagonal characterization, canonical examples, and non-isomorphism of
  the product and Łukasiewicz t-norms.
- `Order.ContinuousTNorm.lt_mul_of_lt_of_pos`, `Order.ContinuousTNorm.mul_lt_of_lt_of_pos`,
  `Order.ContinuousTNorm.isIso_product_of_isArchimedean_of_pos`,
  `Order.ContinuousTNorm.isIso_lukasiewicz_of_isArchimedean_of_nilpotent`,
  `Order.ContinuousTNorm.isIso_product_or_lukasiewicz_of_isArchimedean`: conditional strict
  monotonicity and classification of strict and nilpotent Archimedean continuous triangular norms
  up to order-isomorphism.

## References

* Junche Yu, Dexue Zhang, *Continuous [0,1]-lattices and injective [0,1]-approach spaces*,
  arXiv:2102.02939 (2021) (source licensed under CC BY 4.0).
-/

public section

open unitInterval Set.Icc

namespace TNorm

/-! ### Order-isomorphisms of triangular norms -/

private lemma orderIso_zero (φ : unitInterval ≃o unitInterval) : φ 0 = 0 :=
  le_antisymm (φ.le_symm_apply.mp nonneg') nonneg'

private lemma orderIso_one (φ : unitInterval ≃o unitInterval) : φ 1 = 1 :=
  le_antisymm le_one' (φ.symm_apply_le.mp le_one')

/-- Two triangular norms $T_1$ and $T_2$ on $[0, 1]$ are order-isomorphic if there exists an order
isomorphism $\varphi : [0, 1] \simeq_o [0, 1]$ such that
$\varphi(T_1(x, y)) = T_2(\varphi(x), \varphi(y))$ for all $x, y \in [0, 1]$. -/
def IsIso (T₁ T₂ : TNorm) : Prop :=
  ∃ φ : unitInterval ≃o unitInterval, ∀ x y : unitInterval, φ (T₁ x y) = T₂ (φ x) (φ y)

/-- Definitional unfolding of `TNorm.IsIso`. -/
theorem isIso_def (T₁ T₂ : TNorm) :
    T₁.IsIso T₂ =
      ∃ φ : unitInterval ≃o unitInterval, ∀ x y : unitInterval, φ (T₁ x y) = T₂ (φ x) (φ y) := by
  rfl

/-- Equivalence characterization of `TNorm.IsIso`. -/
@[simp, grind =]
theorem isIso_iff {T₁ T₂ : TNorm} :
    T₁.IsIso T₂ ↔
      ∃ φ : unitInterval ≃o unitInterval, ∀ x y : unitInterval, φ (T₁ x y) = T₂ (φ x) (φ y) := by
  rfl

/-- Reflexivity of `TNorm.IsIso`. -/
@[refl]
theorem IsIso.refl (T : TNorm) : T.IsIso T :=
  ⟨OrderIso.refl unitInterval, fun _ _ ↦ rfl⟩

/-- Symmetry of `TNorm.IsIso`. -/
@[symm]
theorem IsIso.symm {T₁ T₂ : TNorm} (h : T₁.IsIso T₂) : T₂.IsIso T₁ := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨φ.symm, fun x y ↦ φ.injective ?_⟩
  rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply, φ.apply_symm_apply]

/-- Transitivity of `TNorm.IsIso`. -/
@[trans]
theorem IsIso.trans {T₁ T₂ T₃ : TNorm} (h₁₂ : T₁.IsIso T₂) (h₂₃ : T₂.IsIso T₃) :
    T₁.IsIso T₃ := by
  rcases h₁₂ with ⟨φ, hφ⟩
  rcases h₂₃ with ⟨ψ, hψ⟩
  refine ⟨φ.trans ψ, fun x y ↦ ?_⟩
  simp only [OrderIso.trans_apply, hφ, hψ]

private lemma map_idempotent_iff_of_intertwine {T₁ T₂ : TNorm} (φ : unitInterval ≃o unitInterval)
    (hφ : ∀ x y : unitInterval, φ (T₁ x y) = T₂ (φ x) (φ y)) (p : unitInterval) :
    T₂ (φ p) (φ p) = φ p ↔ T₁ p p = p := by
  rw [← hφ, φ.injective.eq_iff]

private lemma map_resid_le_of_intertwine {T₁ T₂ : TNorm} (φ : unitInterval ≃o unitInterval)
    (hφ : ∀ x y : unitInterval, φ (T₁ x y) = T₂ (φ x) (φ y)) (x y : unitInterval) :
    φ (T₁.resid x y) ≤ T₂.resid (φ x) (φ y) := by
  rw [← φ.le_symm_apply, ← Subtype.coe_le_coe, T₁.coe_resid]
  refine csSup_le (T₁.residSet_nonempty x y) ?_
  rintro r ⟨z, hz, rfl⟩
  rw [Subtype.coe_le_coe, φ.le_symm_apply]
  apply T₂.le_resid_of_mul_le
  rw [← hφ, φ.le_iff_le]
  exact hz

/-- Any order isomorphism $\varphi : [0, 1] \simeq_o [0, 1]$ intertwining $T_1$ and $T_2$
transports the residuum: $\varphi(R_{T_1}(x, y)) = R_{T_2}(\varphi(x), \varphi(y))$. -/
theorem map_resid_of_intertwine {T₁ T₂ : TNorm} (φ : unitInterval ≃o unitInterval)
    (hφ : ∀ x y : unitInterval, φ (T₁ x y) = T₂ (φ x) (φ y)) (x y : unitInterval) :
    φ (T₁.resid x y) = T₂.resid (φ x) (φ y) := by
  have hsymm : ∀ u v : unitInterval, φ.symm (T₂ u v) = T₁ (φ.symm u) (φ.symm v) := fun u v ↦
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply, φ.apply_symm_apply])
  apply le_antisymm (map_resid_le_of_intertwine φ hφ x y)
  rw [← φ.symm_apply_le]
  simpa only [φ.symm_apply_apply] using map_resid_le_of_intertwine φ.symm hsymm (φ x) (φ y)

/-- Order-isomorphic triangular norms are simultaneously jointly continuous on $[0, 1]^2$. -/
theorem IsIso.continuous_iff {T₁ T₂ : TNorm} (h : T₁.IsIso T₂) :
    Continuous (fun p : unitInterval × unitInterval ↦ T₁ p.1 p.2) ↔
      Continuous (fun p : unitInterval × unitInterval ↦ T₂ p.1 p.2) := by
  have imp : ∀ {A B : TNorm}, A.IsIso B →
      Continuous (fun p : unitInterval × unitInterval ↦ A p.1 p.2) →
      Continuous (fun p : unitInterval × unitInterval ↦ B p.1 p.2) := by
    rintro A B ⟨φ, hφ⟩ hA
    have hcont : Continuous fun p : unitInterval × unitInterval ↦
        φ (A (φ.symm p.1) (φ.symm p.2)) :=
      φ.toHomeomorph.continuous.comp <| hA.comp <|
        (φ.symm.toHomeomorph.continuous.comp continuous_fst).prodMk
          (φ.symm.toHomeomorph.continuous.comp continuous_snd)
    refine hcont.congr fun p ↦ ?_
    rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply]
  exact ⟨imp h, imp h.symm⟩

/-- Order-isomorphic triangular norms are simultaneously residuated or non-residuated. -/
theorem IsIso.isResiduated_iff {T₁ T₂ : TNorm} (h : T₁.IsIso T₂) :
    T₁.IsResiduated ↔ T₂.IsResiduated := by
  have imp : ∀ {A B : TNorm}, A.IsIso B → A.IsResiduated → B.IsResiduated := by
    rintro A B ⟨φ, hφ⟩ hA
    rw [isResiduated_iff_resid_mul_le]
    intro x y
    have hx := φ.apply_symm_apply x
    have hy := φ.apply_symm_apply y
    rw [← hx, ← hy, ← map_resid_of_intertwine φ hφ, ← hφ, φ.le_iff_le]
    exact hA.resid_mul_le (φ.symm x) (φ.symm y)
  exact ⟨imp h, imp h.symm⟩

/-! ### Private iterated t-norm powers for the Ling representation theorem -/

private def npow (T : TNorm) (x : unitInterval) : ℕ → unitInterval
  | 0 => 1
  | n + 1 => T x (npow T x n)

private lemma npow_zero (T : TNorm) (x : unitInterval) : T.npow x 0 = 1 := rfl

private lemma npow_succ (T : TNorm) (x : unitInterval) (n : ℕ) :
    T.npow x (n + 1) = T x (T.npow x n) := rfl

private lemma npow_one (T : TNorm) (x : unitInterval) : T.npow x 1 = x := T.one_right x

private lemma npow_two (T : TNorm) (x : unitInterval) : T.npow x 2 = T x x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, npow_succ, npow_one]

private lemma one_npow (T : TNorm) (n : ℕ) : T.npow 1 n = 1 := by
  induction n with
  | zero => exact T.npow_zero 1
  | succ n ih => rw [npow_succ, ih, T.one_left]

private lemma zero_npow (T : TNorm) {n : ℕ} (hn : n ≠ 0) : T.npow 0 n = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n => rw [npow_succ, T.zero_left]

private lemma npow_add (T : TNorm) (x : unitInterval) (m n : ℕ) :
    T.npow x (m + n) = T (T.npow x m) (T.npow x n) := by
  induction m with
  | zero => rw [Nat.zero_add, npow_zero, T.one_left]
  | succ m ih => rw [Nat.succ_add, npow_succ, npow_succ, ih, T.assoc]

private lemma npow_mul (T : TNorm) (x : unitInterval) (m n : ℕ) :
    T.npow x (m * n) = T.npow (T.npow x m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, npow_zero, npow_zero]
  | succ n ih => rw [Nat.mul_succ, npow_succ, ← ih, npow_add, T.comm]

private lemma npow_mono (T : TNorm) (n : ℕ) : Monotone (fun x : unitInterval ↦ T.npow x n) := by
  intro x y hxy
  induction n with
  | zero => dsimp only; rw [npow_zero, npow_zero]
  | succ n ih => exact T.mono hxy ih

private lemma npow_antitone (T : TNorm) (x : unitInterval) : Antitone (T.npow x) := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [npow_add]
  exact T.le_left (T.npow x m) (T.npow x k)

/-! ### Archimedean triangular norms -/

/-- A triangular norm $T$ on $[0, 1]$ is Archimedean (in the interior idempotent-free sense,
coinciding with the classical Archimedean property for continuous t-norms) if its only idempotent
elements are $0$ and $1$. -/
def IsArchimedean (T : TNorm) : Prop :=
  ∀ x : unitInterval, T x x = x ↔ x = 0 ∨ x = 1

/-- Definitional unfolding of `TNorm.IsArchimedean`. -/
theorem isArchimedean_def (T : TNorm) :
    T.IsArchimedean = ∀ x : unitInterval, T x x = x ↔ x = 0 ∨ x = 1 := by rfl

/-- Equivalence characterization of `TNorm.IsArchimedean`. -/
@[simp, grind =]
theorem isArchimedean_iff {T : TNorm} :
    T.IsArchimedean ↔ ∀ x : unitInterval, T x x = x ↔ x = 0 ∨ x = 1 := by rfl

/-- Strict diagonal characterization of `TNorm.IsArchimedean`: $T(x, x) < x$ for all
$0 < x < 1$. -/
theorem isArchimedean_iff_lt (T : TNorm) :
    T.IsArchimedean ↔ ∀ x : unitInterval, 0 < x → x < 1 → T x x < x := by
  rw [isArchimedean_iff]
  refine ⟨fun h x hx0 hx1 ↦ lt_of_le_of_ne (T.le_left x x) fun heq ↦ ?_, fun h x ↦ ?_⟩
  · rcases (h x).mp heq with rfl | rfl
    · exact lt_irrefl 0 hx0
    · exact lt_irrefl 1 hx1
  · refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra hne
      push Not at hne
      have hx0 : 0 < x := lt_of_le_of_ne nonneg' hne.1.symm
      have hx1 : x < 1 := lt_of_le_of_ne le_one' hne.2
      exact (h x hx0 hx1).ne hx
    · rintro (rfl | rfl)
      · exact T.zero_left 0
      · exact T.one_left 1

/-- Order-isomorphic triangular norms are simultaneously Archimedean or non-Archimedean. -/
theorem IsIso.isArchimedean_iff {T₁ T₂ : TNorm} (h : T₁.IsIso T₂) :
    T₁.IsArchimedean ↔ T₂.IsArchimedean := by
  have imp : ∀ {A B : TNorm}, A.IsIso B → A.IsArchimedean → B.IsArchimedean := by
    rintro A B ⟨φ, hφ⟩ hA x
    rw [← φ.apply_symm_apply x, map_idempotent_iff_of_intertwine φ hφ, hA]
    refine ⟨?_, ?_⟩
    · rintro (h0 | h1)
      · left; rw [φ.apply_symm_apply, ← orderIso_zero φ, ← h0, φ.apply_symm_apply]
      · right; rw [φ.apply_symm_apply, ← orderIso_one φ, ← h1, φ.apply_symm_apply]
    · rw [φ.apply_symm_apply]
      rintro (rfl | rfl)
      · left; exact orderIso_zero φ.symm
      · right; exact orderIso_one φ.symm
  exact ⟨imp h, imp h.symm⟩

/-- The product triangular norm is Archimedean. -/
theorem isArchimedean_product : product.IsArchimedean := by
  rw [product.isArchimedean_iff_lt]
  intro x hx0 hx1
  rw [← Subtype.coe_lt_coe, coe_product]
  exact mul_lt_of_lt_one_right (coe_pos.mpr hx0) (coe_lt_one.mpr hx1)

/-- The Łukasiewicz triangular norm is Archimedean. -/
theorem isArchimedean_lukasiewicz : lukasiewicz.IsArchimedean := by
  rw [lukasiewicz.isArchimedean_iff_lt]
  intro x hx0 hx1
  rw [← Subtype.coe_lt_coe, coe_lukasiewicz]
  exact max_lt (coe_pos.mpr hx0) (by linarith [coe_lt_one.mpr hx1])

/-- The Gödel (minimum) triangular norm is not Archimedean. -/
theorem not_isArchimedean_godel : ¬ godel.IsArchimedean := by
  intro h
  have hid : godel halfUnitInterval halfUnitInterval = halfUnitInterval := by
    rw [godel_apply, min_self]
  rcases (h halfUnitInterval).mp hid with h0 | h1
  · exact halfUnitInterval_ne_zero h0
  · exact halfUnitInterval_ne_one h1

/-- No binary ordinal gluing across an interior pivot $0 < p < 1$ is Archimedean. -/
theorem not_isArchimedean_ordinalGlue (T₁ T₂ : TNorm) (p : unitInterval) (hp0 : 0 < p)
    (hp1 : p < 1) :
    ¬ (ordinalGlue T₁ T₂ p hp0 hp1).IsArchimedean := by
  intro h
  rcases (h p).mp (ordinalGlue_apply_pivot T₁ T₂ p hp0 hp1) with rfl | rfl
  · exact lt_irrefl 0 hp0
  · exact lt_irrefl 1 hp1

/-- The product and Łukasiewicz triangular norms are not order-isomorphic. -/
theorem not_isIso_product_lukasiewicz : ¬ product.IsIso lukasiewicz := by
  rintro ⟨φ, hφ⟩
  have hsymm := φ.apply_symm_apply halfUnitInterval
  set u := φ.symm halfUnitInterval
  have hu0 : u ≠ 0 := fun hu ↦ halfUnitInterval_ne_zero (by rw [← hsymm, hu, orderIso_zero])
  have hprod : product u u ≠ 0 := by
    intro h0
    have hval : (u : ℝ) * (u : ℝ) = 0 := by
      simpa only [coe_product, coe_zero] using congrArg Subtype.val h0
    rcases mul_eq_zero.mp hval with h1 | h1 <;> exact hu0 (Subtype.ext h1)
  have hluk : lukasiewicz halfUnitInterval halfUnitInterval = 0 := by
    apply Subtype.ext
    rw [coe_lukasiewicz, coe_halfUnitInterval, coe_zero]
    norm_num
  have himg : φ (product u u) = 0 := by
    rw [hφ, hsymm, hluk]
  exact hprod (φ.injective (himg.trans (orderIso_zero φ).symm))

end TNorm

namespace Order

namespace ContinuousTNorm

/-! ### Archimedean limits, conditional strict monotonicity, and classification -/

private lemma continuous_npow (T : ContinuousTNorm) (n : ℕ) :
    Continuous (fun x : unitInterval ↦ T.toTNorm.npow x n) := by
  induction n with
  | zero => simpa only [TNorm.npow_zero] using continuous_const
  | succ n ih =>
    exact (T.continuous'.comp (continuous_id.prodMk ih)).congr fun x ↦
      (T.toTNorm.npow_succ x n).symm

private lemma iInf_npow_eq_zero (T : ContinuousTNorm) (hA : T.toTNorm.IsArchimedean)
    {x : unitInterval} (hx : x < 1) :
    (⨅ n : ℕ, T.toTNorm.npow x n) = 0 := by
  set L := ⨅ n : ℕ, T.toTNorm.npow x n
  have hne : (Set.range (T.toTNorm.npow x)).Nonempty := Set.range_nonempty _
  have hL_eq : L = sInf (Set.range (T.toTNorm.npow x)) :=
    (sInf_range (f := T.toTNorm.npow x)).symm
  have hid : T.toTNorm L L = L := by
    apply le_antisymm (T.toTNorm.le_left L L)
    change L ≤ T L L
    rw [hL_eq, T.sInf_mul hne (sInf (Set.range (T.toTNorm.npow x)))]
    refine le_iInf₂ fun a ha ↦ ?_
    rcases ha with ⟨m, rfl⟩
    change L ≤ T (T.toTNorm.npow x m) (sInf (Set.range (T.toTNorm.npow x)))
    rw [T.mul_sInf (T.toTNorm.npow x m) hne]
    refine le_iInf₂ fun b hb ↦ ?_
    rcases hb with ⟨n, rfl⟩
    change L ≤ T.toTNorm (T.toTNorm.npow x m) (T.toTNorm.npow x n)
    rw [← TNorm.npow_add]
    exact iInf_le (T.toTNorm.npow x) (m + n)
  have hL_lt : L < 1 := (iInf_le (T.toTNorm.npow x) 1).trans_lt (by rwa [TNorm.npow_one])
  rcases (hA L).mp hid with h0 | h1
  · exact h0
  · exact absurd h1 hL_lt.ne

/-- Conditional strict left monotonicity for Archimedean continuous triangular norms: if $x < y$
and $0 < T(y, z)$, then $T(x, z) < T(y, z)$. -/
theorem lt_mul_of_lt_of_pos (T : ContinuousTNorm) (hA : T.toTNorm.IsArchimedean)
    {x y z : unitInterval} (hxy : x < y) (hyz : 0 < T y z) :
    T x z < T y z := by
  refine lt_of_le_of_ne (T.toTNorm.mono hxy.le le_rfl) fun heq ↦ ?_
  have hx_mem : x ∈ Set.Icc (T 0 y) (T 1 y) := by
    change x ∈ Set.Icc (T.toTNorm 0 y) (T.toTNorm 1 y)
    rw [T.toTNorm.zero_left, T.toTNorm.one_left]
    exact ⟨nonneg', hxy.le⟩
  obtain ⟨u, -, huy⟩ :=
    intermediate_value_Icc zero_le_one (T.continuous_left y).continuousOn hx_mem
  dsimp only at huy
  have hu1 : u < 1 := lt_of_le_of_ne le_one' fun hu ↦
    hxy.ne (by change T.toTNorm u y = x at huy; rw [← huy, hu, T.toTNorm.one_left])
  set w := T y z
  have huw : ∀ n : ℕ, T.toTNorm (T.toTNorm.npow u n) w = w := by
    intro n
    induction n with
    | zero => rw [TNorm.npow_zero, T.toTNorm.one_left]
    | succ n ih =>
      rw [TNorm.npow_succ, T.toTNorm.assoc, ih]
      calc
        T.toTNorm u w = T.toTNorm u (T.toTNorm y z) := rfl
        _ = T.toTNorm (T.toTNorm u y) z := (T.toTNorm.assoc u y z).symm
        _ = T.toTNorm x z := by rw [← T.coe_toTNorm] at huy; rw [huy]
        _ = w := heq
  have hw0 : w = 0 := by
    have hne : (Set.range (T.toTNorm.npow u)).Nonempty := Set.range_nonempty _
    calc
      w = ⨅ _ : ℕ, w := (ciInf_const (a := w)).symm
      _ = ⨅ n : ℕ, T.toTNorm (T.toTNorm.npow u n) w := iInf_congr fun n ↦ (huw n).symm
      _ = ⨅ a ∈ Set.range (T.toTNorm.npow u), T a w :=
        (iInf_range (g := fun a ↦ T a w)).symm
      _ = T (sInf (Set.range (T.toTNorm.npow u))) w := (T.sInf_mul hne w).symm
      _ = T.toTNorm (⨅ n : ℕ, T.toTNorm.npow u n) w := by rw [sInf_range]; rfl
      _ = T.toTNorm 0 w := by rw [T.iInf_npow_eq_zero hA hu1]
      _ = 0 := T.toTNorm.zero_left w
  exact hyz.ne' hw0

/-- Conditional strict right monotonicity for Archimedean continuous triangular norms: if $x < y$
and $0 < T(z, y)$, then $T(z, x) < T(z, y)$. -/
theorem mul_lt_of_lt_of_pos (T : ContinuousTNorm) (hA : T.toTNorm.IsArchimedean)
    {x y z : unitInterval} (hxy : x < y) (hzy : 0 < T z y) :
    T z x < T z y := by
  change T.toTNorm z x < T.toTNorm z y
  rw [T.toTNorm.comm z x, T.toTNorm.comm z y]
  exact T.lt_mul_of_lt_of_pos hA hxy (by change 0 < T.toTNorm y z; rwa [T.toTNorm.comm y z])

private lemma exists_npow_eq (T : ContinuousTNorm) {n : ℕ} (hn : 1 ≤ n) (y : unitInterval) :
    ∃ r : unitInterval, T.toTNorm.npow r n = y := by
  have hy_mem : y ∈ Set.Icc (T.toTNorm.npow 0 n) (T.toTNorm.npow 1 n) := by
    rw [T.toTNorm.zero_npow (by omega), T.toTNorm.one_npow]
    exact ⟨nonneg', le_one'⟩
  obtain ⟨r, -, hr⟩ :=
    intermediate_value_Icc zero_le_one (T.continuous_npow n).continuousOn hy_mem
  exact ⟨r, hr⟩

private lemma dense_unitInterval_of_forall_Ioo {s : Set unitInterval}
    (hIoo : ∀ a b : unitInterval, a < b → ∃ x ∈ s, x ∈ Set.Ioo a b) :
    Dense s := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨a, b, hab, hsub⟩ := hU.exists_Ioo_subset hne
  obtain ⟨x, hxs, hxab⟩ := hIoo a b hab
  exact ⟨x, hsub hxab, hxs⟩

private noncomputable def orderIsoOfDenseOrderEquiv {ι : Type*}
    (f₁ f₂ : ι → unitInterval)
    (hle : ∀ i j : ι, f₁ i ≤ f₁ j ↔ f₂ i ≤ f₂ j)
    (hd₁ : Dense (Set.range f₁)) (hd₂ : Dense (Set.range f₂)) :
    unitInterval ≃o unitInterval :=
  let φ : unitInterval → unitInterval := fun x ↦ sSup {y | ∃ i : ι, f₁ i ≤ x ∧ y = f₂ i}
  have hφ_apply : ∀ i₀ : ι, φ (f₁ i₀) = f₂ i₀ := fun i₀ ↦ by
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨i₀, le_rfl, rfl⟩)
    rintro _ ⟨i, hi, rfl⟩
    exact (hle i i₀).mp hi
  have hφ_zero : φ 0 = 0 := by
    refine le_antisymm (sSup_le ?_) nonneg'
    rintro _ ⟨i, hi, rfl⟩
    by_contra hlt
    have hpos : 0 < f₂ i := lt_of_not_ge hlt
    rcases dense_iff_inter_open.mp hd₂ (Set.Iio (f₂ i)) isOpen_Iio ⟨0, hpos⟩ with
      ⟨_, hq, j, rfl⟩
    have hlt₁ : f₁ j < f₁ i := lt_of_not_ge (mt (hle i j).mp (not_le_of_gt hq))
    exact (nonneg' (t := f₁ j)).not_gt (hlt₁.trans_le hi)
  have hφ_one : φ 1 = 1 := by
    refine le_antisymm le_one' ?_
    by_contra hlt
    have hlt' : φ 1 < 1 := lt_of_not_ge hlt
    rcases dense_iff_inter_open.mp hd₂ (Set.Ioi (φ 1)) isOpen_Ioi ⟨1, hlt'⟩ with
      ⟨_, hq, j, rfl⟩
    have hle1 : f₂ j ≤ φ 1 :=
      le_sSup (s := {y | ∃ i : ι, f₁ i ≤ 1 ∧ y = f₂ i}) ⟨j, le_one', rfl⟩
    exact (not_le_of_gt hq) hle1
  have hφ_mono : Monotone φ := fun _ _ hxy ↦
    sSup_le_sSup fun _ ⟨i, hi, hy⟩ ↦ ⟨i, hi.trans hxy, hy⟩
  have hφ_strict : StrictMono φ := by
    intro x y hxy
    rcases dense_iff_inter_open.mp hd₁ (Set.Ioo x y) isOpen_Ioo (exists_between hxy) with
      ⟨_, hx₁, i₁, rfl⟩
    rcases dense_iff_inter_open.mp hd₁ (Set.Ioo (f₁ i₁) y) isOpen_Ioo (exists_between hx₁.2) with
      ⟨_, hx₂, i₂, rfl⟩
    have hle₁ : φ x ≤ f₂ i₁ := by
      refine sSup_le ?_
      rintro _ ⟨i, hi, rfl⟩
      exact (hle i i₁).mp (hi.trans hx₁.1.le)
    have hlt₁₂ : f₂ i₁ < f₂ i₂ := lt_of_not_ge (mt (hle i₂ i₁).mpr (not_le_of_gt hx₂.1))
    have hle₂ : f₂ i₂ ≤ φ y := le_sSup ⟨i₂, hx₂.2.le, rfl⟩
    exact (hle₁.trans_lt hlt₁₂).trans_le hle₂
  have hφ_dense : DenseRange φ :=
    hd₂.mono (Set.range_subset_iff.mpr fun i ↦ ⟨f₁ i, hφ_apply i⟩)
  have hφ_cont : Continuous φ := hφ_mono.continuous_of_denseRange hφ_dense
  have hφ_surj : Function.Surjective φ := by
    intro z
    have hz : z ∈ Set.Icc (φ 0) (φ 1) := by
      rw [hφ_zero, hφ_one]; exact ⟨nonneg', le_one'⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hz
    exact ⟨x, hx⟩
  StrictMono.orderIsoOfSurjective φ hφ_strict hφ_surj

private lemma orderIsoOfDenseOrderEquiv_apply_range {ι : Type*}
    (f₁ f₂ : ι → unitInterval)
    (hle : ∀ i j : ι, f₁ i ≤ f₁ j ↔ f₂ i ≤ f₂ j)
    (hd₁ : Dense (Set.range f₁)) (hd₂ : Dense (Set.range f₂)) (i₀ : ι) :
    orderIsoOfDenseOrderEquiv f₁ f₂ hle hd₁ hd₂ (f₁ i₀) = f₂ i₀ := by
  dsimp only [orderIsoOfDenseOrderEquiv, StrictMono.orderIsoOfSurjective]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨i₀, le_rfl, rfl⟩)
  rintro _ ⟨i, hi, rfl⟩
  exact (hle i i₀).mp hi

private lemma intertwine_of_dense_range {ι : Type*} (S₁ S₂ : ContinuousTNorm)
    (f₁ : ι → unitInterval) (hd₁ : Dense (Set.range f₁))
    (Φ : unitInterval ≃o unitInterval)
    (h_on : ∀ i j : ι, Φ (S₁ (f₁ i) (f₁ j)) = S₂ (Φ (f₁ i)) (Φ (f₁ j))) :
    ∀ x y : unitInterval, Φ (S₁.toTNorm x y) = S₂.toTNorm (Φ x) (Φ y) := by
  have hΦ : Continuous Φ := Φ.toHomeomorph.continuous
  have hg₁ : Continuous fun p : unitInterval × unitInterval ↦ Φ (S₁ p.1 p.2) :=
    hΦ.comp S₁.continuous
  have hg₂ : Continuous fun p : unitInterval × unitInterval ↦ S₂ (Φ p.1) (Φ p.2) :=
    S₂.continuous.comp ((hΦ.comp continuous_fst).prodMk (hΦ.comp continuous_snd))
  have hclosed : IsClosed {p : unitInterval × unitInterval | Φ (S₁ p.1 p.2) = S₂ (Φ p.1) (Φ p.2)} :=
    isClosed_eq hg₁ hg₂
  have hsub : Set.range f₁ ×ˢ Set.range f₁ ⊆
      {p : unitInterval × unitInterval | Φ (S₁ p.1 p.2) = S₂ (Φ p.1) (Φ p.2)} := by
    rintro ⟨_, _⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact h_on i j
  have huniv : (Set.univ : Set (unitInterval × unitInterval)) ⊆
      {p : unitInterval × unitInterval | Φ (S₁ p.1 p.2) = S₂ (Φ p.1) (Φ p.2)} := by
    rw [← (hd₁.prod hd₁).closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  exact fun x y ↦ huniv (Set.mem_univ (x, y))

private noncomputable def iterSqrt (S : ContinuousTNorm) (c : unitInterval) : ℕ → unitInterval
  | 0 => c
  | k + 1 => Classical.choose (S.exists_npow_eq (by omega : 1 ≤ 2) (iterSqrt S c k))

private lemma iterSqrt_zero (S : ContinuousTNorm) (c : unitInterval) :
    iterSqrt S c 0 = c := rfl

private lemma npow_two_iterSqrt_succ (S : ContinuousTNorm) (c : unitInterval) (k : ℕ) :
    S.toTNorm.npow (iterSqrt S c (k + 1)) 2 = iterSqrt S c k :=
  Classical.choose_spec (S.exists_npow_eq (by omega : 1 ≤ 2) (iterSqrt S c k))

private lemma mul_iterSqrt_succ (S : ContinuousTNorm) (c : unitInterval) (k : ℕ) :
    S (iterSqrt S c (k + 1)) (iterSqrt S c (k + 1)) = iterSqrt S c k := by
  change S.toTNorm (iterSqrt S c (k + 1)) (iterSqrt S c (k + 1)) = iterSqrt S c k
  rw [← S.toTNorm.npow_two, npow_two_iterSqrt_succ]

private lemma iterSqrt_pos_and_lt_one (S : ContinuousTNorm) {c : unitInterval}
    (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    0 < iterSqrt S c k ∧ iterSqrt S c k < 1 := by
  induction k with
  | zero => exact ⟨hc0, hc1⟩
  | succ k ih =>
    refine ⟨lt_of_le_of_ne nonneg' fun h0 ↦ ?_, lt_of_le_of_ne le_one' fun h1 ↦ ?_⟩
    · have hk := mul_iterSqrt_succ S c k
      change S.toTNorm (iterSqrt S c (k + 1)) (iterSqrt S c (k + 1)) = iterSqrt S c k at hk
      rw [← h0, S.toTNorm.zero_left] at hk
      exact ih.1.ne hk
    · have hk := mul_iterSqrt_succ S c k
      change S.toTNorm (iterSqrt S c (k + 1)) (iterSqrt S c (k + 1)) = iterSqrt S c k at hk
      rw [h1, S.toTNorm.one_left] at hk
      exact ih.2.ne hk.symm

private lemma npow_iterSqrt_add (S : ContinuousTNorm) (c : unitInterval) (k j m : ℕ) :
    S.toTNorm.npow (iterSqrt S c (k + j)) (2 ^ j * m) = S.toTNorm.npow (iterSqrt S c k) m := by
  induction j with
  | zero => simp only [Nat.add_zero, pow_zero, one_mul]
  | succ j ih =>
    have hexp : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
    rw [← Nat.add_assoc, hexp, S.toTNorm.npow_mul, npow_two_iterSqrt_succ, ih]

private lemma npow_two_pow_iterSqrt (S : ContinuousTNorm) (c : unitInterval) (k : ℕ) :
    S.toTNorm.npow (iterSqrt S c k) (2 ^ k) = c := by
  simpa only [Nat.zero_add, mul_one, iterSqrt_zero, TNorm.npow_one] using
    npow_iterSqrt_add S c 0 k 1

private lemma iSup_iterSqrt_eq_one (S : ContinuousTNorm) (hA : S.toTNorm.IsArchimedean)
    {c : unitInterval} (hc0 : 0 < c) :
    (⨆ k : ℕ, iterSqrt S c k) = 1 := by
  set M := ⨆ k : ℕ, iterSqrt S c k
  have hid : S.toTNorm M M = M := by
    refine le_antisymm (S.toTNorm.le_left M M) (iSup_le fun k ↦ ?_)
    rw [← mul_iterSqrt_succ S c k]
    exact S.toTNorm.mono (le_iSup (iterSqrt S c) (k + 1)) (le_iSup (iterSqrt S c) (k + 1))
  have hM0 : M ≠ 0 := ne_of_gt (hc0.trans_le (le_iSup (iterSqrt S c) 0))
  rcases (hA M).mp hid with h0 | h1
  · exact absurd h0 hM0
  · exact h1

private lemma exists_iterSqrt_npow_mem_Ioo (S : ContinuousTNorm) (hA : S.toTNorm.IsArchimedean)
    {c : unitInterval} (hc0 : 0 < c) (hc1 : c < 1) {a b : unitInterval} (hab : a < b) :
    ∃ k m : ℕ, S.toTNorm.npow (iterSqrt S c k) m ∈ Set.Ioo a b ∧
      ∀ N : ℕ, S.toTNorm.npow (iterSqrt S c k) N = 0 → m ≤ N := by
  classical
  have hsup : S 1 b = ⨆ x ∈ Set.range (iterSqrt S c), S x b := by
    rw [← iSup_iterSqrt_eq_one S hA hc0, ← sSup_range, S.sSup_mul]
  change S.toTNorm 1 b = ⨆ x ∈ Set.range (iterSqrt S c), S.toTNorm x b at hsup
  rw [S.toTNorm.one_left, iSup_range] at hsup
  have hnot_le : ¬ ∀ k : ℕ, S.toTNorm (iterSqrt S c k) b ≤ a := fun hall ↦
    hab.not_ge (hsup ▸ iSup_le hall)
  push Not at hnot_le
  obtain ⟨k, hk⟩ := hnot_le
  have hb0 : 0 < b := nonneg'.trans_lt hab
  have hek1 : iterSqrt S c k < 1 := (iterSqrt_pos_and_lt_one S hc0 hc1 k).2
  have hex : ∃ m : ℕ, S.toTNorm.npow (iterSqrt S c k) m < b := by
    by_contra hall
    push Not at hall
    have hle : b ≤ ⨅ m : ℕ, S.toTNorm.npow (iterSqrt S c k) m := le_iInf hall
    rw [S.iInf_npow_eq_zero hA hek1] at hle
    exact hb0.not_ge hle
  set m := Nat.find hex
  have hm_lt : S.toTNorm.npow (iterSqrt S c k) m < b := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, S.toTNorm.npow_zero] at hm_lt
    exact hm_lt.not_ge le_one'
  obtain ⟨n, hmn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hn_ge : b ≤ S.toTNorm.npow (iterSqrt S c k) n :=
    le_of_not_gt (Nat.find_min hex (by omega))
  have ha_lt : a < S.toTNorm.npow (iterSqrt S c k) m := by
    rw [hmn, S.toTNorm.npow_succ]
    exact hk.trans_le (S.toTNorm.mono le_rfl hn_ge)
  refine ⟨k, m, ⟨ha_lt, hm_lt⟩, fun N hN ↦ le_of_not_gt fun hNm ↦ ?_⟩
  exact (Nat.find_min hex hNm) (hN.symm ▸ hb0)

private lemma strict_npow_pos {S : TNorm} (hpos : ∀ x : unitInterval, 0 < x → 0 < S x x)
    {x : unitInterval} (hx : 0 < x) (m : ℕ) :
    0 < S.npow x m := by
  have hmul : ∀ u v : unitInterval, 0 < u → 0 < v → 0 < S u v := fun u v hu hv ↦
    (hpos (min u v) (lt_min hu hv)).trans_le (S.mono (min_le_left u v) (min_le_right u v))
  induction m with
  | zero => rw [TNorm.npow_zero]; exact zero_lt_one
  | succ m ih => rw [TNorm.npow_succ]; exact hmul x _ hx ih

private lemma strict_dyadic_le_iff (S : ContinuousTNorm) (hA : S.toTNorm.IsArchimedean)
    (hpos : ∀ x : unitInterval, 0 < x → 0 < S x x) (p₁ p₂ : ℕ × ℕ) :
    S.toTNorm.npow (iterSqrt S halfUnitInterval p₁.1) p₁.2 ≤
      S.toTNorm.npow (iterSqrt S halfUnitInterval p₂.1) p₂.2 ↔
      2 ^ p₁.1 * p₂.2 ≤ 2 ^ p₂.1 * p₁.2 := by
  have hc0 : 0 < halfUnitInterval := by
    rw [← coe_pos, coe_halfUnitInterval]; norm_num
  have hc1 : halfUnitInterval < 1 := by
    rw [← coe_lt_one, coe_halfUnitInterval]; norm_num
  set K := p₁.1 + p₂.1
  have he₁ : S.toTNorm.npow (iterSqrt S halfUnitInterval p₁.1) p₁.2 =
      S.toTNorm.npow (iterSqrt S halfUnitInterval K) (2 ^ p₂.1 * p₁.2) :=
    (npow_iterSqrt_add S halfUnitInterval p₁.1 p₂.1 p₁.2).symm
  have he₂ : S.toTNorm.npow (iterSqrt S halfUnitInterval p₂.1) p₂.2 =
      S.toTNorm.npow (iterSqrt S halfUnitInterval K) (2 ^ p₁.1 * p₂.2) := by
    rw [show K = p₂.1 + p₁.1 by omega]
    exact (npow_iterSqrt_add S halfUnitInterval p₂.1 p₁.1 p₂.2).symm
  rw [he₁, he₂]
  set eK := iterSqrt S halfUnitInterval K
  have heK0 : 0 < eK := (iterSqrt_pos_and_lt_one S hc0 hc1 K).1
  have heK1 : eK < 1 := (iterSqrt_pos_and_lt_one S hc0 hc1 K).2
  have hanti : StrictAnti (S.toTNorm.npow eK) := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    rw [S.toTNorm.npow_succ]
    have hw : 0 < S 1 (S.toTNorm.npow eK n) := by
      change 0 < S.toTNorm 1 (S.toTNorm.npow eK n)
      rw [S.toTNorm.one_left]; exact strict_npow_pos hpos heK0 n
    exact (S.lt_mul_of_lt_of_pos hA heK1 hw).trans_eq (S.toTNorm.one_left _)
  exact hanti.le_iff_ge

/-- Every strict Archimedean continuous triangular norm ($T(x, x) > 0$ for all $x > 0$) is
order-isomorphic to the product triangular norm. -/
theorem isIso_product_of_isArchimedean_of_pos (T : ContinuousTNorm)
    (hA : T.toTNorm.IsArchimedean) (hpos : ∀ x : unitInterval, 0 < x → 0 < T x x) :
    TNorm.product.IsIso T.toTNorm := by
  have hc0 : 0 < halfUnitInterval := by
    rw [← coe_pos, coe_halfUnitInterval]; norm_num
  have hc1 : halfUnitInterval < 1 := by
    rw [← coe_lt_one, coe_halfUnitInterval]; norm_num
  have hp_pos : ∀ x : unitInterval, 0 < x → 0 < product x x := fun x hx ↦ by
    rw [product_apply, ← coe_pos, coe_mul]
    exact mul_pos (coe_pos.mpr hx) (coe_pos.mpr hx)
  let f₁ : ℕ × ℕ → unitInterval :=
    fun p ↦ TNorm.product.npow (iterSqrt product halfUnitInterval p.1) p.2
  let f₂ : ℕ × ℕ → unitInterval :=
    fun p ↦ T.toTNorm.npow (iterSqrt T halfUnitInterval p.1) p.2
  have hle : ∀ i j : ℕ × ℕ, f₁ i ≤ f₁ j ↔ f₂ i ≤ f₂ j := fun i j ↦
    (strict_dyadic_le_iff product TNorm.isArchimedean_product hp_pos i j).trans
      (strict_dyadic_le_iff T hA hpos i j).symm
  have hd₁ : Dense (Set.range f₁) := dense_unitInterval_of_forall_Ioo fun a b hab ↦ by
    obtain ⟨k, m, hmem, -⟩ :=
      exists_iterSqrt_npow_mem_Ioo product TNorm.isArchimedean_product hc0 hc1 hab
    exact ⟨f₁ (k, m), ⟨(k, m), rfl⟩, hmem⟩
  have hd₂ : Dense (Set.range f₂) := dense_unitInterval_of_forall_Ioo fun a b hab ↦ by
    obtain ⟨k, m, hmem, -⟩ := exists_iterSqrt_npow_mem_Ioo T hA hc0 hc1 hab
    exact ⟨f₂ (k, m), ⟨(k, m), rfl⟩, hmem⟩
  let Φ := orderIsoOfDenseOrderEquiv f₁ f₂ hle hd₁ hd₂
  have hΦ_range : ∀ p : ℕ × ℕ, Φ (f₁ p) = f₂ p :=
    orderIsoOfDenseOrderEquiv_apply_range f₁ f₂ hle hd₁ hd₂
  refine ⟨Φ, intertwine_of_dense_range product T f₁ hd₁ Φ fun i j ↦ ?_⟩
  let q : ℕ × ℕ := (i.1 + j.1, 2 ^ j.1 * i.2 + 2 ^ i.1 * j.2)
  have hf₁_mul : product (f₁ i) (f₁ j) = f₁ q := by
    have hi_eq : TNorm.product.npow (iterSqrt product halfUnitInterval i.1) i.2 =
        TNorm.product.npow (iterSqrt product halfUnitInterval (i.1 + j.1)) (2 ^ j.1 * i.2) :=
      (npow_iterSqrt_add product halfUnitInterval i.1 j.1 i.2).symm
    have hj_eq : TNorm.product.npow (iterSqrt product halfUnitInterval j.1) j.2 =
        TNorm.product.npow (iterSqrt product halfUnitInterval (i.1 + j.1))
          (2 ^ i.1 * j.2) := by
      rw [Nat.add_comm i.1 j.1]
      exact (npow_iterSqrt_add product halfUnitInterval j.1 i.1 j.2).symm
    dsimp only [f₁, q]
    change TNorm.product (TNorm.product.npow (iterSqrt product halfUnitInterval i.1) i.2)
        (TNorm.product.npow (iterSqrt product halfUnitInterval j.1) j.2) =
      TNorm.product.npow (iterSqrt product halfUnitInterval (i.1 + j.1))
        (2 ^ j.1 * i.2 + 2 ^ i.1 * j.2)
    rw [hi_eq, hj_eq, ← TNorm.npow_add]
  have hf₂_mul : T (f₂ i) (f₂ j) = f₂ q := by
    have hi_eq := (npow_iterSqrt_add T halfUnitInterval i.1 j.1 i.2).symm
    have hj_eq : T.toTNorm.npow (iterSqrt T halfUnitInterval j.1) j.2 =
        T.toTNorm.npow (iterSqrt T halfUnitInterval (i.1 + j.1)) (2 ^ i.1 * j.2) := by
      rw [Nat.add_comm i.1 j.1]
      exact (npow_iterSqrt_add T halfUnitInterval j.1 i.1 j.2).symm
    dsimp only [f₂, q]
    change T.toTNorm (T.toTNorm.npow (iterSqrt T halfUnitInterval i.1) i.2)
        (T.toTNorm.npow (iterSqrt T halfUnitInterval j.1) j.2) =
      T.toTNorm.npow (iterSqrt T halfUnitInterval (i.1 + j.1))
        (2 ^ j.1 * i.2 + 2 ^ i.1 * j.2)
    rw [hi_eq, hj_eq, ← TNorm.npow_add]
  rw [hf₁_mul, hΦ_range, hΦ_range, hΦ_range, hf₂_mul]

private noncomputable def nilpotentPivot (S : ContinuousTNorm) : unitInterval :=
  sSup {x : unitInterval | S x x = 0}

private lemma nilpotentPivot_spec (S : ContinuousTNorm) (hA : S.toTNorm.IsArchimedean)
    (hnil : ∃ x : unitInterval, 0 < x ∧ S x x = 0) :
    0 < nilpotentPivot S ∧ nilpotentPivot S < 1 ∧
      S (nilpotentPivot S) (nilpotentPivot S) = 0 ∧
      ∀ d : unitInterval, S d (nilpotentPivot S) = 0 ↔ d ≤ nilpotentPivot S := by
  set c := nilpotentPivot S
  obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := hnil
  have hc0 : 0 < c := hx₀_pos.trans_le (le_sSup hx₀_eq)
  have hZ_closed : IsClosed {x : unitInterval | S x x = 0} :=
    isClosed_eq (S.continuous.comp (continuous_id.prodMk continuous_id)) continuous_const
  have hne : {x : unitInterval | S x x = 0}.Nonempty := ⟨0, S.toTNorm.zero_left 0⟩
  have hcc : S c c = 0 := by
    have hmem : c ∈ closure {x : unitInterval | S x x = 0} :=
      (isLUB_sSup _).mem_closure hne
    rwa [hZ_closed.closure_eq] at hmem
  have hc1 : c < 1 := lt_of_le_of_ne le_one' fun h1 ↦ by
    have hcc' : S.toTNorm c c = 0 := hcc
    rw [h1, S.toTNorm.one_left] at hcc'
    exact zero_ne_one hcc'.symm
  refine ⟨hc0, hc1, hcc, fun d ↦ ⟨fun hdc ↦ ?_, fun hdc ↦ le_antisymm ?_ nonneg'⟩⟩
  · by_contra hgt
    have hcd : c < d := lt_of_not_ge hgt
    obtain ⟨c₁, hc₁⟩ := S.exists_npow_eq (by omega : 1 ≤ 2) c
    obtain ⟨d₁, hd₁⟩ := S.exists_npow_eq (by omega : 1 ≤ 2) d
    rw [TNorm.npow_two] at hc₁ hd₁
    have hc₁d₁ : c₁ < d₁ := lt_of_not_ge fun hd₁c₁ ↦
      hcd.not_ge (hd₁ ▸ hc₁ ▸ S.toTNorm.mono hd₁c₁ hd₁c₁)
    have hpos' : 0 < S d₁ c₁ :=
      (hc₁ ▸ hc0).trans_le (S.toTNorm.mono hc₁d₁.le le_rfl)
    have hlt_c : c < S d₁ c₁ := hc₁ ▸ S.lt_mul_of_lt_of_pos hA hc₁d₁ hpos'
    have hsq0 : S (S d₁ c₁) (S d₁ c₁) = 0 := by
      change S.toTNorm (S.toTNorm d₁ c₁) (S.toTNorm d₁ c₁) = 0
      calc
        S.toTNorm (S.toTNorm d₁ c₁) (S.toTNorm d₁ c₁) =
            S.toTNorm d₁ (S.toTNorm c₁ (S.toTNorm d₁ c₁)) := S.toTNorm.assoc d₁ c₁ (S.toTNorm d₁ c₁)
        _ = S.toTNorm d₁ (S.toTNorm d₁ (S.toTNorm c₁ c₁)) := by
          rw [S.toTNorm.comm c₁ (S.toTNorm d₁ c₁), S.toTNorm.assoc d₁ c₁ c₁]
        _ = S.toTNorm (S.toTNorm d₁ d₁) (S.toTNorm c₁ c₁) :=
          (S.toTNorm.assoc d₁ d₁ (S.toTNorm c₁ c₁)).symm
        _ = S.toTNorm d c := by rw [hd₁, hc₁]
        _ = 0 := hdc
    exact hlt_c.not_ge (le_sSup hsq0)
  · exact (S.toTNorm.mono hdc le_rfl).trans_eq hcc

private abbrev NilDyadicIdx : Type := {p : ℕ × ℕ // p.2 ≤ 2 ^ (p.1 + 1)}

private lemma nilpotent_dyadic_props (S : ContinuousTNorm) (hA : S.toTNorm.IsArchimedean)
    (hnil : ∃ x : unitInterval, 0 < x ∧ S x x = 0) :
    let c := nilpotentPivot S
    (∀ k : ℕ, S.toTNorm.npow (iterSqrt S c k) (2 ^ (k + 1)) = 0) ∧
    (∀ k : ℕ, 0 < S.toTNorm.npow (iterSqrt S c k) (2 ^ (k + 1) - 1)) ∧
    (∀ i j : NilDyadicIdx,
      S.toTNorm.npow (iterSqrt S c i.val.1) i.val.2 ≤
          S.toTNorm.npow (iterSqrt S c j.val.1) j.val.2 ↔
        2 ^ (i.val.1 + 1) * j.val.2 ≤ 2 ^ (j.val.1 + 1) * i.val.2) := by
  obtain ⟨hc0, hc1, hcc, hdc_iff⟩ := nilpotentPivot_spec S hA hnil
  set c := nilpotentPivot S
  have hzero : ∀ k : ℕ, S.toTNorm.npow (iterSqrt S c k) (2 ^ (k + 1)) = 0 := fun k ↦ by
    have hexp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hexp, S.toTNorm.npow_add, npow_two_pow_iterSqrt]
    exact hcc
  have hpos_pred : ∀ k : ℕ, 0 < S.toTNorm.npow (iterSqrt S c k) (2 ^ (k + 1) - 1) := fun k ↦ by
    have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    set ek := iterSqrt S c k
    set v := S.toTNorm.npow ek (2 ^ k - 1)
    have hek_v : S ek v = c := by
      have hexp : (2 ^ k - 1) + 1 = 2 ^ k := by omega
      change S.toTNorm ek (S.toTNorm.npow ek (2 ^ k - 1)) = c
      rw [← S.toTNorm.npow_succ, hexp, npow_two_pow_iterSqrt]
    have hek1 : ek < 1 := (iterSqrt_pos_and_lt_one S hc0 hc1 k).2
    have hpos_v : 0 < S 1 v := by
      change 0 < S.toTNorm 1 v
      rw [S.toTNorm.one_left]
      exact (hek_v ▸ hc0).trans_le (S.toTNorm.le_right ek v)
    have hc_lt_v : c < v := by
      calc
        c = S ek v := hek_v.symm
        _ < S 1 v := S.lt_mul_of_lt_of_pos hA hek1 hpos_v
        _ = v := S.toTNorm.one_left v
    have hexp2 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    rw [hexp2, S.toTNorm.npow_add, npow_two_pow_iterSqrt]
    exact lt_of_le_of_ne nonneg' fun h0 ↦ hc_lt_v.not_ge ((hdc_iff v).mp h0.symm)
  refine ⟨hzero, hpos_pred, fun i j ↦ ?_⟩
  set K := i.val.1 + j.val.1 + 1
  have hi_eq : S.toTNorm.npow (iterSqrt S c i.val.1) i.val.2 =
      S.toTNorm.npow (iterSqrt S c K) (2 ^ (j.val.1 + 1) * i.val.2) := by
    rw [show K = i.val.1 + (j.val.1 + 1) by omega]
    exact (npow_iterSqrt_add S c i.val.1 (j.val.1 + 1) i.val.2).symm
  have hj_eq : S.toTNorm.npow (iterSqrt S c j.val.1) j.val.2 =
      S.toTNorm.npow (iterSqrt S c K) (2 ^ (i.val.1 + 1) * j.val.2) := by
    rw [show K = j.val.1 + (i.val.1 + 1) by omega]
    exact (npow_iterSqrt_add S c j.val.1 (i.val.1 + 1) j.val.2).symm
  rw [hi_eq, hj_eq]
  have hMj : 2 ^ (i.val.1 + 1) * j.val.2 ≤ 2 ^ (K + 1) := by
    calc
      2 ^ (i.val.1 + 1) * j.val.2 ≤ 2 ^ (i.val.1 + 1) * 2 ^ (j.val.1 + 1) :=
        Nat.mul_le_mul_left _ j.property
      _ = 2 ^ (K + 1) := by dsimp [K]; ring
  set eK := iterSqrt S c K
  have heK1 : eK < 1 := (iterSqrt_pos_and_lt_one S hc0 hc1 K).2
  have hstrict : ∀ a b : ℕ, a < b → b ≤ 2 ^ (K + 1) →
      S.toTNorm.npow eK b < S.toTNorm.npow eK a := by
    intro a b hab hb
    have ha_le : a ≤ 2 ^ (K + 1) - 1 := by omega
    have ha_pos : 0 < S 1 (S.toTNorm.npow eK a) := by
      change 0 < S.toTNorm 1 (S.toTNorm.npow eK a)
      rw [S.toTNorm.one_left]
      exact (hpos_pred K).trans_le (S.toTNorm.npow_antitone eK ha_le)
    have hsucc : S.toTNorm.npow eK (a + 1) < S.toTNorm.npow eK a := by
      rw [S.toTNorm.npow_succ]
      exact (S.lt_mul_of_lt_of_pos hA heK1 ha_pos).trans_eq (S.toTNorm.one_left _)
    exact (S.toTNorm.npow_antitone eK hab).trans_lt hsucc
  refine ⟨fun hle ↦ le_of_not_gt fun hgt ↦ (hstrict _ _ hgt hMj).not_ge hle,
    fun hle ↦ S.toTNorm.npow_antitone eK hle⟩

/-- Every nilpotent Archimedean continuous triangular norm ($\exists x > 0,\; T(x, x) = 0$) is
order-isomorphic to the Łukasiewicz triangular norm. -/
theorem isIso_lukasiewicz_of_isArchimedean_of_nilpotent (T : ContinuousTNorm)
    (hA : T.toTNorm.IsArchimedean) (hnil : ∃ x : unitInterval, 0 < x ∧ T x x = 0) :
    TNorm.lukasiewicz.IsIso T.toTNorm := by
  have hluk_nil : ∃ x : unitInterval, 0 < x ∧ lukasiewicz x x = 0 := by
    refine ⟨halfUnitInterval, by rw [← coe_pos, coe_halfUnitInterval]; norm_num, ?_⟩
    apply Subtype.ext
    rw [coe_lukasiewicz, coe_halfUnitInterval, coe_zero]
    norm_num
  obtain ⟨hz₁, _, hle₁⟩ :=
    nilpotent_dyadic_props lukasiewicz TNorm.isArchimedean_lukasiewicz hluk_nil
  obtain ⟨hz₂, _, hle₂⟩ := nilpotent_dyadic_props T hA hnil
  obtain ⟨hc₁0, hc₁1, -, -⟩ :=
    nilpotentPivot_spec lukasiewicz TNorm.isArchimedean_lukasiewicz hluk_nil
  obtain ⟨hc₂0, hc₂1, -, -⟩ := nilpotentPivot_spec T hA hnil
  let f₁ : NilDyadicIdx → unitInterval :=
    fun i ↦ TNorm.lukasiewicz.npow (iterSqrt lukasiewicz
        (nilpotentPivot lukasiewicz) i.val.1) i.val.2
  let f₂ : NilDyadicIdx → unitInterval :=
    fun i ↦ T.toTNorm.npow (iterSqrt T (nilpotentPivot T) i.val.1) i.val.2
  have hle : ∀ i j : NilDyadicIdx, f₁ i ≤ f₁ j ↔ f₂ i ≤ f₂ j := fun i j ↦
    (hle₁ i j).trans (hle₂ i j).symm
  have hd₁ : Dense (Set.range f₁) := dense_unitInterval_of_forall_Ioo fun a b hab ↦ by
    obtain ⟨k, m, hmem, hbd⟩ :=
      exists_iterSqrt_npow_mem_Ioo lukasiewicz TNorm.isArchimedean_lukasiewicz hc₁0 hc₁1 hab
    exact ⟨f₁ ⟨(k, m), hbd (2 ^ (k + 1)) (hz₁ k)⟩, ⟨_, rfl⟩, hmem⟩
  have hd₂ : Dense (Set.range f₂) := dense_unitInterval_of_forall_Ioo fun a b hab ↦ by
    obtain ⟨k, m, hmem, hbd⟩ := exists_iterSqrt_npow_mem_Ioo T hA hc₂0 hc₂1 hab
    exact ⟨f₂ ⟨(k, m), hbd (2 ^ (k + 1)) (hz₂ k)⟩, ⟨_, rfl⟩, hmem⟩
  let Φ := orderIsoOfDenseOrderEquiv f₁ f₂ hle hd₁ hd₂
  have hΦ_range : ∀ i : NilDyadicIdx, Φ (f₁ i) = f₂ i :=
    orderIsoOfDenseOrderEquiv_apply_range f₁ f₂ hle hd₁ hd₂
  refine ⟨Φ, intertwine_of_dense_range lukasiewicz T f₁ hd₁ Φ fun i j ↦ ?_⟩
  let K := i.val.1 + j.val.1 + 1
  let M := 2 ^ (j.val.1 + 1) * i.val.2 + 2 ^ (i.val.1 + 1) * j.val.2
  let q : NilDyadicIdx := ⟨(K, min (2 ^ (K + 1)) M), min_le_left _ _⟩
  have hclamp : ∀ (S : ContinuousTNorm) (c : unitInterval),
      (∀ k : ℕ, S.toTNorm.npow (iterSqrt S c k) (2 ^ (k + 1)) = 0) →
      S (S.toTNorm.npow (iterSqrt S c i.val.1) i.val.2)
          (S.toTNorm.npow (iterSqrt S c j.val.1) j.val.2) =
        S.toTNorm.npow (iterSqrt S c q.val.1) q.val.2 := by
    intro S c hz
    have hi_eq : S.toTNorm.npow (iterSqrt S c i.val.1) i.val.2 =
        S.toTNorm.npow (iterSqrt S c K) (2 ^ (j.val.1 + 1) * i.val.2) := by
      rw [show K = i.val.1 + (j.val.1 + 1) by omega]
      exact (npow_iterSqrt_add S c i.val.1 (j.val.1 + 1) i.val.2).symm
    have hj_eq : S.toTNorm.npow (iterSqrt S c j.val.1) j.val.2 =
        S.toTNorm.npow (iterSqrt S c K) (2 ^ (i.val.1 + 1) * j.val.2) := by
      rw [show K = j.val.1 + (i.val.1 + 1) by omega]
      exact (npow_iterSqrt_add S c j.val.1 (i.val.1 + 1) j.val.2).symm
    change S.toTNorm (S.toTNorm.npow (iterSqrt S c i.val.1) i.val.2)
        (S.toTNorm.npow (iterSqrt S c j.val.1) j.val.2) =
      S.toTNorm.npow (iterSqrt S c K) (min (2 ^ (K + 1)) M)
    rw [hi_eq, hj_eq, ← S.toTNorm.npow_add]
    change S.toTNorm.npow (iterSqrt S c K) M =
      S.toTNorm.npow (iterSqrt S c K) (min (2 ^ (K + 1)) M)
    rcases le_total M (2 ^ (K + 1)) with hleM | hgeM
    · rw [min_eq_right hleM]
    · rw [min_eq_left hgeM, hz K]
      exact le_antisymm ((S.toTNorm.npow_antitone _ hgeM).trans_eq (hz K)) nonneg'
  have hf₁ : lukasiewicz (f₁ i) (f₁ j) = f₁ q :=
    hclamp lukasiewicz (nilpotentPivot lukasiewicz) hz₁
  have hf₂ : T (f₂ i) (f₂ j) = f₂ q := hclamp T (nilpotentPivot T) hz₂
  rw [hf₁, hΦ_range, hΦ_range, hΦ_range, hf₂]

/-- Classification of Archimedean continuous triangular norms: every Archimedean continuous
triangular norm on $[0, 1]$ is order-isomorphic either to the product t-norm or to the Łukasiewicz
t-norm. -/
theorem isIso_product_or_lukasiewicz_of_isArchimedean (T : ContinuousTNorm)
    (hA : T.toTNorm.IsArchimedean) :
    TNorm.product.IsIso T.toTNorm ∨ TNorm.lukasiewicz.IsIso T.toTNorm := by
  by_cases hnil : ∃ x : unitInterval, 0 < x ∧ T x x = 0
  · exact Or.inr (T.isIso_lukasiewicz_of_isArchimedean_of_nilpotent hA hnil)
  · push Not at hnil
    refine Or.inl (T.isIso_product_of_isArchimedean_of_pos hA fun x hx ↦ ?_)
    exact lt_of_le_of_ne nonneg' (hnil x hx).symm

end ContinuousTNorm

end Order
