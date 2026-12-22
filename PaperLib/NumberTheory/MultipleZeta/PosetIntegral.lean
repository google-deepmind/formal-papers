module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Labeled Poset Integrals, Shuffle Splitting, and Vertex Peeling

This module develops Yamamoto-style multiple integrals attached to labeled finite partially ordered
sets:
1. Open order polytopes $\Delta_X = \{t : X \to (0, 1) \mid y < x \implies t_x < t_y\}$
   (`MultipleZeta.orderPolytope`) and complex-valued labeled poset integrals
   $\int_{\Delta_X} \prod_{x \in X} \Omega(\delta(x))(t_x)$ (`MultipleZeta.posetIntegral`),
   including empty and singleton evaluations, invariance under order isomorphisms, integrand
   congruence, and linearity at a single vertex.
2. Adjoining a relation $a < b$ between incomparable elements (`MultipleZeta.adjoinRel`,
   `MultipleZeta.adjoinPartialOrder`), preservation of extremal admissibility
   (`MultipleZeta.IsPosetAdmissible`, `MultipleZeta.IsPosetAdmissible.adjoinPartialOrder`),
   Lebesgue nullity of coordinate hyperplanes (`MultipleZeta.measure_diag_eq_zero`), and
   Yamamoto's general poset shuffle splitting identity
   (`MultipleZeta.posetIntegral_eq_add_adjoinPartialOrder`).
3. Disjoint-sum factorization on $X \oplus Y$ (`MultipleZeta.posetIntegral_sum`) and Fubini
   vertex-peeling reductions at fresh minimal and maximal `Option X` vertices
   (`MultipleZeta.optionMinOrder`, `MultipleZeta.posetIntegral_option_min`,
   `MultipleZeta.optionMaxOrder`, `MultipleZeta.posetIntegral_option_max`).
4. Canonical $(r + 1)$-poset multiple polylogarithm forms (`MultipleZeta.mplPosetForm`) and
   $3$-poset multiple mixed value forms (`MultipleZeta.mmvPosetForm`), together with unconditional
   integrability over $\Delta_X$ for all admissible finite posets
   (`MultipleZeta.integrableOn_mplPosetForm_orderPolytope`,
   `MultipleZeta.integrableOn_mmvPosetForm_orderPolytope`) and nontrivial antichain/chain witnesses.

## Main declarations

- `MultipleZeta.orderPolytope`, `MultipleZeta.posetIntegral`: open order polytope $\Delta_X$ and
  associated complex labeled poset integral.
- `MultipleZeta.posetIntegral_of_isEmpty`, `MultipleZeta.posetIntegral_unique`,
  `MultipleZeta.posetIntegral_congr_orderIso`, `MultipleZeta.posetIntegral_congr_fun`,
  `MultipleZeta.posetIntegral_update_add`, `MultipleZeta.posetIntegral_update_const_mul`,
  `MultipleZeta.posetIntegral_update_sum`: boundary evaluations, order-isomorphism transport,
  1-form congruence, and single-vertex linearity.
- `MultipleZeta.adjoinRel`, `MultipleZeta.adjoinPartialOrder`, `MultipleZeta.IsPosetAdmissible`,
  `MultipleZeta.IsPosetAdmissible.adjoinPartialOrder`, `MultipleZeta.measure_diag_eq_zero`,
  `MultipleZeta.posetIntegral_eq_add_adjoinPartialOrder`: relation adjoining, admissibility,
  diagonal measure-zero lemma, and general poset shuffle splitting.
- `MultipleZeta.posetIntegral_sum`, `MultipleZeta.optionMinOrder`,
  `MultipleZeta.posetIntegral_option_min`, `MultipleZeta.integral_Ioo_natCast_mul_pow`,
  `MultipleZeta.optionMaxOrder`, `MultipleZeta.posetIntegral_option_max`: disjoint-union product
  formula and minimal/maximal vertex-peeling Fubini reductions.
- `MultipleZeta.mplPosetForm`, `MultipleZeta.mmvPosetForm`,
  `MultipleZeta.integrableOn_orderPolytope_of_endpoint_bounds`,
  `MultipleZeta.integrableOn_mplPosetForm_orderPolytope`,
  `MultipleZeta.integrableOn_mmvPosetForm_orderPolytope`: canonical MPL and MMV 1-forms,
  general endpoint-redistribution criterion, and admissible poset integrability theorems.

## References

* Ce Xu, Jianqiang Zhao, *Explicit Relations of Some Variants of Convoluted Multiple Zeta
  Values*, arXiv:2103.01377 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

open MeasureTheory Set

/-! ### 1. Open Order Polytope and Labeled Poset Integral -/

section OrderPolytopeAndIntegral

/-- The open order polytope
$\Delta_X = \{t : X \to \mathbb{R} \mid \forall x,\, t_x \in (0, 1) \text{ and }
\forall x\, y,\, y < x \implies t_x < t_y\}$
associated with a partially ordered type $X$. -/
def orderPolytope (X : Type*) [PartialOrder X] : Set (X → ℝ) :=
  {t | (∀ x, t x ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ x y, y < x → t x < t y}

/-- Definitional characterization of `MultipleZeta.orderPolytope`. -/
theorem orderPolytope_def (X : Type*) [PartialOrder X] :
    orderPolytope X = {t | (∀ x, t x ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ x y, y < x → t x < t y} := rfl

@[simp, grind =]
lemma mem_orderPolytope_iff {X : Type*} [PartialOrder X] {t : X → ℝ} :
    t ∈ orderPolytope X ↔ (∀ x, t x ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ x y, y < x → t x < t y := Iff.rfl

/-- Every coordinate tuple in `orderPolytope X` is antitone ($y \le x \implies t_x \le t_y$). -/
lemma antitone_of_mem_orderPolytope {X : Type*} [PartialOrder X] {t : X → ℝ}
    (ht : t ∈ orderPolytope X) : Antitone t := fun y x hyx ↦
  (eq_or_lt_of_le hyx).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (ht.2 x y hlt).le

/-- For a countable partially ordered type $X$, `orderPolytope X` is measurable in
$X \to \mathbb{R}$. -/
theorem measurableSet_orderPolytope (X : Type*) [PartialOrder X] [Countable X] :
    MeasurableSet (orderPolytope X) := by
  have heq : orderPolytope X = (⋂ x : X, {t : X → ℝ | t x ∈ Set.Ioo (0 : ℝ) 1}) ∩
      ⋂ p : X × X, {t : X → ℝ | p.2 < p.1 → t p.1 < t p.2} := by
    ext t; simp only [mem_orderPolytope_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, Prod.forall]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun x ↦
    measurableSet_Ioo.preimage (measurable_pi_apply x)) (MeasurableSet.iInter fun p ↦ ?_)
  by_cases hp : p.2 < p.1
  · simp only [hp, forall_const]
    exact (isOpen_lt (continuous_apply p.1) (continuous_apply p.2)).measurableSet
  · simp only [hp, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]

/-- For a finite partially ordered type $X$, `orderPolytope X` is open in $X \to \mathbb{R}$. -/
theorem isOpen_orderPolytope (X : Type*) [PartialOrder X] [Finite X] :
    IsOpen (orderPolytope X) := by
  have heq : orderPolytope X = (⋂ x : X, {t : X → ℝ | t x ∈ Set.Ioo (0 : ℝ) 1}) ∩
      ⋂ x : X, ⋂ y : X, {t : X → ℝ | y < x → t x < t y} := by
    ext t; simp only [mem_orderPolytope_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun x ↦ isOpen_Ioo.preimage (continuous_apply x))
    (isOpen_iInter_of_finite fun x ↦ isOpen_iInter_of_finite fun y ↦ ?_)
  by_cases hyx : y < x
  · simp only [hyx, forall_const]; exact isOpen_lt (continuous_apply x) (continuous_apply y)
  · simp only [hyx, IsEmpty.forall_iff, ofPred_true, isOpen_univ]

/-- The labeled poset integral
$J(X, \delta) = \int_{t \in \Delta_X} \prod_{x \in X} \Omega(\delta(x))(t_x)\,dt$
associated with a finite partially ordered set $X$, label map $\delta : X \to L$, and family of
complex 1-form densities $\Omega : L \to \mathbb{R} \to \mathbb{C}$. -/
noncomputable def posetIntegral {X L : Type*} [Fintype X] [PartialOrder X]
    (Ω : L → ℝ → ℂ) (δ : X → L) : ℂ :=
  ∫ t in orderPolytope X, ∏ x : X, Ω (δ x) (t x)

/-- Definitional characterization of `MultipleZeta.posetIntegral`. -/
theorem posetIntegral_def {X L : Type*} [Fintype X] [PartialOrder X]
    (Ω : L → ℝ → ℂ) (δ : X → L) :
    posetIntegral Ω δ = ∫ t in orderPolytope X, ∏ x : X, Ω (δ x) (t x) := rfl

/-- Over an empty poset $X$, the labeled poset integral equals $1$. -/
@[simp]
theorem posetIntegral_of_isEmpty {X L : Type*} [Fintype X] [PartialOrder X] [IsEmpty X]
    (Ω : L → ℝ → ℂ) (δ : X → L) : posetIntegral Ω δ = 1 := by
  have huniv : orderPolytope X = Set.univ := Set.eq_univ_of_forall fun _ ↦
    ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  rw [posetIntegral_def, huniv]
  simp only [Measure.restrict_univ, Finset.univ_eq_empty, Finset.prod_empty, integral_const,
    volume_pi, measureReal_def, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]

/-- Over a singleton poset $X$, `posetIntegral Ω δ` reduces to the 1-dimensional integral
$\int_0^1 \Omega(\delta(\mathrm{default}))(u)\,du$. -/
theorem posetIntegral_unique {X L : Type*} [Fintype X] [PartialOrder X] [Unique X]
    (Ω : L → ℝ → ℂ) (δ : X → L) :
    posetIntegral Ω δ = ∫ u in Set.Ioo (0 : ℝ) 1, Ω (δ default) u := by
  rw [posetIntegral_def]
  let e : (X → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : X ↦ ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_piUnique (fun _ : X ↦ ℝ)
  have heval : ∀ t : X → ℝ, e t = t default := fun _ ↦ rfl
  have hset : e ⁻¹' Set.Ioo (0 : ℝ) 1 = orderPolytope X := by
    ext t
    simp only [mem_preimage, heval, mem_orderPolytope_iff, Unique.forall_iff, lt_irrefl,
      IsEmpty.forall_iff, and_true]
  rw [← hset, ← hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun u ↦ Ω (δ default) u) (Set.Ioo (0 : ℝ) 1)]
  exact setIntegral_congr_fun (measurableSet_Ioo.preimage e.measurable) fun t _ ↦ by
    simp only [Fintype.prod_unique, heval]

/-- Invariance of `posetIntegral` under an order isomorphism $e : X \simeq_o Y$. -/
theorem posetIntegral_congr_orderIso {X Y L : Type*} [Fintype X] [PartialOrder X]
    [Fintype Y] [PartialOrder Y] (e : X ≃o Y) (Ω : L → ℝ → ℂ) (δ : Y → L) :
    posetIntegral Ω (δ ∘ e) = posetIntegral Ω δ := by
  rw [posetIntegral_def, posetIntegral_def]
  let em : (X → ℝ) ≃ᵐ (Y → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Y ↦ ℝ) e.toEquiv
  have hmp : MeasurePreserving em volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Y ↦ ℝ) e.toEquiv
  have hem : ∀ (t : X → ℝ) (x : X), em t (e x) = t x :=
    Equiv.piCongrLeft_apply_apply (fun _ : Y ↦ ℝ) e.toEquiv
  have hset : em ⁻¹' orderPolytope Y = orderPolytope X := by
    ext t; simp only [mem_preimage, mem_orderPolytope_iff]
    refine ⟨fun h ↦ ⟨fun x ↦ hem t x ▸ h.1 (e x), fun x x' hlt ↦ ?_⟩, fun h ↦ ⟨fun y ↦ ?_, ?_⟩⟩
    · rw [← hem t x, ← hem t x']; exact h.2 (e x) (e x') (e.lt_iff_lt.mpr hlt)
    · obtain ⟨x, rfl⟩ := e.surjective y; exact hem t x ▸ h.1 x
    · intro y y' hlt; obtain ⟨x, rfl⟩ := e.surjective y; obtain ⟨x', rfl⟩ := e.surjective y'
      rw [hem t x, hem t x']; exact h.2 x x' (e.lt_iff_lt.mp hlt)
  rw [← hmp.setIntegral_preimage_emb em.measurableEmbedding
    (fun t : Y → ℝ ↦ ∏ y : Y, Ω (δ y) (t y)) (orderPolytope Y), hset]
  refine setIntegral_congr_fun (measurableSet_orderPolytope X) fun t _ ↦ ?_
  dsimp only [Function.comp_def]; rw [← e.toEquiv.prod_comp]
  exact Finset.prod_congr rfl fun x _ ↦ by
    change Ω (δ (e x)) (t x) = Ω (δ (e x)) (em t (e x)); rw [hem t x]

/-- Pointwise congruence for `posetIntegral`: if $\Omega_1(\delta(x))$ and $\Omega_2(\delta(x))$
agree on $(0, 1)$ for every $x \in X$, then `posetIntegral Ω₁ δ = posetIntegral Ω₂ δ`. -/
theorem posetIntegral_congr_fun {X L : Type*} [Fintype X] [PartialOrder X]
    {Ω₁ Ω₂ : L → ℝ → ℂ} {δ : X → L}
    (h : ∀ x, ∀ u ∈ Set.Ioo (0 : ℝ) 1, Ω₁ (δ x) u = Ω₂ (δ x) u) :
    posetIntegral Ω₁ δ = posetIntegral Ω₂ δ :=
  setIntegral_congr_fun (measurableSet_orderPolytope X) fun t ht ↦
    Finset.prod_congr rfl fun x _ ↦ h x (t x) (ht.1 x)

private lemma prod_erase_update_eq {X L : Type*} [Fintype X] [DecidableEq X]
    (Ω : L → ℝ → ℂ) (δ : X → L) (v : X) (l : L) (t : X → ℝ) :
    ∏ x ∈ Finset.univ.erase v, Ω (Function.update δ v l x) (t x) =
      ∏ x ∈ Finset.univ.erase v, Ω (δ x) (t x) :=
  Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

/-- Single-vertex additivity of `posetIntegral` when replacing the 1-form at vertex $v \in X$ by a
pointwise sum on $(0, 1)$. -/
theorem posetIntegral_update_add {X L : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (Ω : L → ℝ → ℂ) (δ : X → L) (v : X) (a b c : L)
    (hab : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Ω c u = Ω a u + Ω b u)
    (ha : IntegrableOn (fun t : X → ℝ ↦ ∏ x, Ω (Function.update δ v a x) (t x)) (orderPolytope X))
    (hb : IntegrableOn (fun t : X → ℝ ↦ ∏ x, Ω (Function.update δ v b x) (t x)) (orderPolytope X)) :
    posetIntegral Ω (Function.update δ v c) =
      posetIntegral Ω (Function.update δ v a) + posetIntegral Ω (Function.update δ v b) := by
  rw [posetIntegral_def, posetIntegral_def, posetIntegral_def, ← integral_add ha hb]
  refine setIntegral_congr_fun (measurableSet_orderPolytope X) fun t ht ↦ ?_
  change ∏ x, Ω (Function.update δ v c x) (t x) =
    (∏ x, Ω (Function.update δ v a x) (t x)) + ∏ x, Ω (Function.update δ v b x) (t x)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
    prod_erase_update_eq, prod_erase_update_eq, prod_erase_update_eq]
  simp only [Function.update_self, hab (t v) (ht.1 v), mul_add]

/-- Single-vertex scalar linearity of `posetIntegral` when scaling the 1-form at vertex $v \in X$
by a constant $r \in \mathbb{C}$ on $(0, 1)$. -/
theorem posetIntegral_update_const_mul {X L : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (Ω : L → ℝ → ℂ) (δ : X → L) (v : X) (a b : L) (r : ℂ)
    (hr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Ω b u = r * Ω a u) :
    posetIntegral Ω (Function.update δ v b) = r * posetIntegral Ω (Function.update δ v a) := by
  rw [posetIntegral_def, posetIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_orderPolytope X) fun t ht ↦ ?_
  change ∏ x, Ω (Function.update δ v b x) (t x) = r * ∏ x, Ω (Function.update δ v a x) (t x)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ v), prod_erase_update_eq, prod_erase_update_eq]
  simp only [Function.update_self, hr (t v) (ht.1 v)]; ring

/-- Single-vertex finite-sum linearity of `posetIntegral` when the 1-form at vertex $v \in X$
decomposes as a finite sum on $(0, 1)$. -/
theorem posetIntegral_update_sum {X L ι : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (s : Finset ι) (Ω : L → ℝ → ℂ) (δ : X → L) (v : X) (c : L) (a : ι → L)
    (hsum : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Ω c u = ∑ i ∈ s, Ω (a i) u)
    (hint : ∀ i ∈ s, IntegrableOn (fun t : X → ℝ ↦ ∏ x, Ω (Function.update δ v (a i) x) (t x))
      (orderPolytope X)) :
    posetIntegral Ω (Function.update δ v c) =
      ∑ i ∈ s, posetIntegral Ω (Function.update δ v (a i)) := by
  simp only [posetIntegral_def]; rw [← integral_finsetSum s hint]
  refine setIntegral_congr_fun (measurableSet_orderPolytope X) fun t ht ↦ ?_
  change ∏ x, Ω (Function.update δ v c x) (t x) =
    ∑ i ∈ s, ∏ x, Ω (Function.update δ v (a i) x) (t x)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), prod_erase_update_eq, Function.update_self,
    hsum (t v) (ht.1 v), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), prod_erase_update_eq, Function.update_self]

end OrderPolytopeAndIntegral

/-! ### 2. Adjoining a Relation and General Poset Shuffle Splitting -/

section AdjoinAndShuffle

/-- The transitive closure relation obtained from the partial order on $X$ by adjoining $a \le b$:
$x \le_{a,b} y \iff x \le y \lor (x \le a \land b \le y)$. -/
def adjoinRel {X : Type*} [PartialOrder X] (a b : X) (x y : X) : Prop :=
  x ≤ y ∨ (x ≤ a ∧ b ≤ y)

/-- Definitional characterization of `MultipleZeta.adjoinRel`. -/
theorem adjoinRel_def {X : Type*} [PartialOrder X] (a b x y : X) :
    adjoinRel a b x y = (x ≤ y ∨ (x ≤ a ∧ b ≤ y)) := rfl

@[simp, grind =]
lemma adjoinRel_iff {X : Type*} [PartialOrder X] {a b x y : X} :
    adjoinRel a b x y ↔ x ≤ y ∨ (x ≤ a ∧ b ≤ y) := Iff.rfl

/-- The partial order $X_a^b$ obtained from a partial order $X$ by adjoining the relation
$a < b$ whenever $\neg(b \le a)$. -/
@[instance_reducible]
def adjoinPartialOrder {X : Type*} [PartialOrder X] (a b : X) (hba : ¬ b ≤ a) :
    PartialOrder X where
  le := adjoinRel a b
  lt x y := adjoinRel a b x y ∧ ¬ adjoinRel a b y x
  le_refl _ := Or.inl le_rfl
  le_trans := by
    rintro x y z (hxy | ⟨hxa, hby⟩) (hyz | ⟨hya, hbz⟩)
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr ⟨hxy.trans hya, hbz⟩
    · exact Or.inr ⟨hxa, hby.trans hyz⟩
    · exact False.elim (hba (hby.trans hya))
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := by
    rintro x y (hxy | ⟨hxa, hby⟩) (hyx | ⟨hya, hbx⟩)
    · exact hxy.antisymm hyx
    · exact False.elim (hba (hbx.trans (hxy.trans hya)))
    · exact False.elim (hba (hby.trans (hyx.trans hxa)))
    · exact False.elim (hba (hby.trans hya))

@[simp]
lemma adjoinPartialOrder_le_iff {X : Type*} [PartialOrder X] {a b : X} (hba : ¬ b ≤ a) {x y : X} :
    @LE.le X (adjoinPartialOrder a b hba).toLE x y ↔ x ≤ y ∨ (x ≤ a ∧ b ≤ y) := Iff.rfl

lemma adjoinPartialOrder_lt_iff {X : Type*} [PartialOrder X] {a b : X} (hba : ¬ b ≤ a) {x y : X} :
    @LT.lt X (adjoinPartialOrder a b hba).toLT x y ↔ x < y ∨ (x ≤ a ∧ b ≤ y) := by
  change (adjoinRel a b x y ∧ ¬ adjoinRel a b y x) ↔ x < y ∨ (x ≤ a ∧ b ≤ y)
  simp only [adjoinRel_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ h1.imp (fun hxy ↦ lt_of_le_of_ne hxy fun heq ↦ h2 (Or.inl heq.symm.le)) id,
    fun h ↦ ⟨h.imp le_of_lt id, ?_⟩⟩
  rintro (hyx | ⟨hya, hbx⟩)
  · exact h.elim (fun hlt ↦ hlt.not_ge hyx) fun ⟨hxa, hby⟩ ↦ hba (hby.trans (hyx.trans hxa))
  · exact h.elim (fun hlt ↦ hba (hbx.trans (hlt.le.trans hya))) fun ⟨_, hby⟩ ↦ hba (hby.trans hya)

/-- Extremal admissibility predicate for a labeled poset $(X, \delta)$: every minimal element of
$X$ satisfies $P_{\min}(\delta(x))$ and every maximal element satisfies $P_{\max}(\delta(x))$. -/
def IsPosetAdmissible {X L : Type*} [PartialOrder X]
    (Pmin Pmax : L → Prop) (δ : X → L) : Prop :=
  (∀ x, IsMin x → Pmin (δ x)) ∧ (∀ x, IsMax x → Pmax (δ x))

/-- Definitional characterization of `MultipleZeta.IsPosetAdmissible`. -/
theorem isPosetAdmissible_def {X L : Type*} [PartialOrder X]
    (Pmin Pmax : L → Prop) (δ : X → L) :
    IsPosetAdmissible Pmin Pmax δ =
      ((∀ x, IsMin x → Pmin (δ x)) ∧ (∀ x, IsMax x → Pmax (δ x))) := rfl

@[simp, grind =]
lemma isPosetAdmissible_iff {X L : Type*} [PartialOrder X]
    {Pmin Pmax : L → Prop} {δ : X → L} :
    IsPosetAdmissible Pmin Pmax δ ↔
      (∀ x, IsMin x → Pmin (δ x)) ∧ (∀ x, IsMax x → Pmax (δ x)) := Iff.rfl

/-- Positive non-vacuity witness on the nontrivial chain `Fin 2`: the labeling $0 \mapsto 0$,
$1 \mapsto 1$ is admissible for $P_{\min}(\varepsilon) := (\varepsilon \ne 1)$ and
$P_{\max}(\varepsilon) := (\varepsilon \ne 0)$. -/
theorem isPosetAdmissible_fin_two :
    IsPosetAdmissible (fun ε : ℕ ↦ ε ≠ 1) (fun ε : ℕ ↦ ε ≠ 0) (fun i : Fin 2 ↦ (i : ℕ)) := by
  rw [isPosetAdmissible_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> fin_cases i
  · decide
  · exact absurd (hi (show (0 : Fin 2) ≤ 1 by decide)) (by decide)
  · exact absurd (hi (show (0 : Fin 2) ≤ 1 by decide)) (by decide)
  · decide

/-- Negative non-tautology witness on the nontrivial chain `Fin 2`: the reversed labeling
$0 \mapsto 1$, $1 \mapsto 0$ fails `IsPosetAdmissible`. -/
theorem not_isPosetAdmissible_fin_two :
    ¬ IsPosetAdmissible (fun ε : ℕ ↦ ε ≠ 1) (fun ε : ℕ ↦ ε ≠ 0)
      (fun i : Fin 2 ↦ 1 - (i : ℕ)) := by
  rw [isPosetAdmissible_iff]
  exact fun ⟨hmin, _⟩ ↦ hmin 0 (fun j _ ↦ Fin.zero_le j) rfl

/-- Adjoining a relation $a < b$ (with $\neg(b \le a)$) preserves `IsPosetAdmissible` because
every minimal (resp. maximal) element of $X_a^b$ is already minimal (resp. maximal) in $X$. -/
theorem IsPosetAdmissible.adjoinPartialOrder {X L : Type*} [PartialOrder X]
    {Pmin Pmax : L → Prop} {δ : X → L} (h : IsPosetAdmissible Pmin Pmax δ)
    (a b : X) (hba : ¬ b ≤ a) :
    @IsPosetAdmissible X L (MultipleZeta.adjoinPartialOrder a b hba) Pmin Pmax δ :=
  ⟨fun x hxmin ↦ h.1 x fun _ hyx ↦
      (hxmin (Or.inl hyx)).elim id fun ⟨hxa, hby⟩ ↦ False.elim (hba (hby.trans (hyx.trans hxa))),
    fun x hxmax ↦ h.2 x fun _ hxy ↦
      (hxmax (Or.inl hxy)).elim id fun ⟨hya, hbx⟩ ↦ False.elim (hba (hbx.trans (hxy.trans hya)))⟩

/-- The open order polytope of $X_a^b$ equals the slice $\{t \in \Delta_X \mid t_b < t_a\}$. -/
theorem orderPolytope_adjoinPartialOrder_eq {X : Type*} [PartialOrder X]
    (a b : X) (hba : ¬ b ≤ a) :
    @orderPolytope X (adjoinPartialOrder a b hba) =
      orderPolytope X ∩ {t : X → ℝ | t b < t a} := by
  ext t
  change ((∀ x, t x ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ x y, @LT.lt X (adjoinPartialOrder a b hba).toLT y x → t x < t y) ↔
    t ∈ orderPolytope X ∧ t b < t a
  simp only [adjoinPartialOrder_lt_iff, mem_orderPolytope_iff]
  exact ⟨fun ⟨htI, hlt⟩ ↦ ⟨⟨htI, fun x y hyx ↦ hlt x y (Or.inl hyx)⟩,
      hlt b a (Or.inr ⟨le_rfl, le_rfl⟩)⟩,
    fun ⟨ht, htba⟩ ↦ ⟨ht.1, fun x y h ↦ h.elim (ht.2 x y) fun ⟨hya, hbx⟩ ↦
      (antitone_of_mem_orderPolytope ht hbx).trans_lt
        (htba.trans_le (antitone_of_mem_orderPolytope ht hya))⟩⟩

/-- In a finite coordinate space $X \to \mathbb{R}$, the diagonal hyperplane
$\{t \mid t_a = t_b\}$ for $a \ne b$ has Lebesgue measure zero. -/
theorem measure_diag_eq_zero {X : Type*} [Fintype X] {a b : X} (hab : a ≠ b) :
    volume {t : X → ℝ | t a = t b} = 0 := by
  classical
  let φ : (X → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a - LinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) b
  have hset : {t : X → ℝ | t a = t b} = (LinearMap.ker φ : Set (X → ℝ)) := by
    ext t; simp only [mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.sub_apply,
      LinearMap.proj_apply, sub_eq_zero]
  rw [hset]
  refine Measure.addHaar_submodule volume (LinearMap.ker φ) fun htop ↦ ?_
  have hmem : Pi.single a (1 : ℝ) ∈ LinearMap.ker φ := htop.symm ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hmem
  simp only [φ, LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hab.symm, sub_zero, one_ne_zero] at hmem

/-- Integrability of an integrand on `orderPolytope X` implies integrability on the refined
order polytope of `adjoinPartialOrder a b hba`. -/
theorem integrableOn_adjoinPartialOrder {X E : Type*} [Fintype X] [PartialOrder X]
    [NormedAddCommGroup E] {f : (X → ℝ) → E} {a b : X} (hba : ¬ b ≤ a)
    (hf : IntegrableOn f (orderPolytope X)) :
    IntegrableOn f (@orderPolytope X (adjoinPartialOrder a b hba)) := by
  rw [orderPolytope_adjoinPartialOrder_eq]; exact hf.mono_set Set.inter_subset_left

/-- **Yamamoto's General Poset Shuffle Splitting**: if $a, b \in X$ are incomparable
($\neg(a \le b)$ and $\neg(b \le a)$) and $\prod_{x \in X} \Omega(\delta(x))(t_x)$ is integrable
on $\Delta_X$, then it is integrable on both $\Delta_{X_a^b}$ and $\Delta_{X_b^a}$ and
$J(X) = J(X_a^b) + J(X_b^a)$. -/
theorem posetIntegral_eq_add_adjoinPartialOrder {X L : Type*} [Fintype X] [PartialOrder X]
    {a b : X} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) {Ω : L → ℝ → ℂ} {δ : X → L}
    (hint : IntegrableOn (fun t : X → ℝ ↦ ∏ x : X, Ω (δ x) (t x)) (orderPolytope X)) :
    posetIntegral Ω δ =
      @posetIntegral X L _ (adjoinPartialOrder a b hba) Ω δ +
      @posetIntegral X L _ (adjoinPartialOrder b a hab) Ω δ := by
  have hne : a ≠ b := fun h ↦ hab h.le
  let S₁ : Set (X → ℝ) := @orderPolytope X (adjoinPartialOrder a b hba)
  let S₂ : Set (X → ℝ) := @orderPolytope X (adjoinPartialOrder b a hab)
  have hS₁_eq : S₁ = orderPolytope X ∩ {t : X → ℝ | t b < t a} :=
    orderPolytope_adjoinPartialOrder_eq a b hba
  have hS₂_eq : S₂ = orderPolytope X ∩ {t : X → ℝ | t a < t b} :=
    orderPolytope_adjoinPartialOrder_eq b a hab
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
    rw [hS₁_eq] at ht₁; rw [hS₂_eq] at ht₂; exact lt_asymm ht₁.2.out ht₂.2.out
  have hae : orderPolytope X =ᵐ[volume] (S₁ ∪ S₂ : Set (X → ℝ)) := by
    have hsub : S₁ ∪ S₂ ⊆ orderPolytope X := by
      rw [hS₁_eq, hS₂_eq]; exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
    have hdiff : orderPolytope X \ (S₁ ∪ S₂) ⊆ {t : X → ℝ | t a = t b} := fun t ⟨ht, hnot⟩ ↦ by
      rw [hS₁_eq, hS₂_eq] at hnot
      rcases lt_trichotomy (t a) (t b) with hlt | heq | hgt
      · exact False.elim (hnot (Or.inr ⟨ht, hlt⟩))
      · exact heq
      · exact False.elim (hnot (Or.inl ⟨ht, hgt⟩))
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_diag_eq_zero hne),
      measure_mono_null (sdiff_eq_empty.mpr hsub ▸ Set.Subset.rfl) measure_empty⟩
  rw [posetIntegral_def, setIntegral_congr_set hae,
    setIntegral_union hdisj (@measurableSet_orderPolytope X (adjoinPartialOrder b a hab) _)
      (integrableOn_adjoinPartialOrder hba hint) (integrableOn_adjoinPartialOrder hab hint)]
  rfl

end AdjoinAndShuffle

/-! ### 3. Disjoint Union and Fubini Vertex-Peeling Reductions -/

section SumAndOptionPeeling

/-- Over a disjoint sum poset $X \oplus Y$, the labeled poset integral factors as the product of
the poset integrals on $X$ and on $Y$:
$J(X \oplus Y, \delta_1 \oplus \delta_2) = J(X, \delta_1) \cdot J(Y, \delta_2)$. -/
theorem posetIntegral_sum {X Y L : Type*} [Fintype X] [PartialOrder X]
    [Fintype Y] [PartialOrder Y] (Ω : L → ℝ → ℂ) (δ₁ : X → L) (δ₂ : Y → L) :
    posetIntegral Ω (Sum.elim δ₁ δ₂) = posetIntegral Ω δ₁ * posetIntegral Ω δ₂ := by
  rw [posetIntegral_def, posetIntegral_def, posetIntegral_def, ← setIntegral_prod_mul,
    ← Measure.volume_eq_prod]
  let em : ((X ⊕ Y) → ℝ) ≃ᵐ (X → ℝ) × (Y → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : X ⊕ Y ↦ ℝ)
  have hmp : MeasurePreserving em volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : X ⊕ Y ↦ ℝ)
  have hset : em ⁻¹' (orderPolytope X ×ˢ orderPolytope Y) = orderPolytope (X ⊕ Y) := by
    ext t; simp only [mem_preimage, mem_prod, mem_orderPolytope_iff, em,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply]
    refine ⟨fun ⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩ ↦ ⟨by rintro (x | y); exacts [hX1 x, hY1 y], ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨fun x ↦ h1 (.inl x),
        fun x x' hlt ↦ h2 (.inl x) (.inl x') (Sum.inl_lt_inl_iff.mpr hlt)⟩,
        ⟨fun y ↦ h1 (.inr y),
        fun y y' hlt ↦ h2 (.inr y) (.inr y') (Sum.inr_lt_inr_iff.mpr hlt)⟩⟩⟩
    rintro (x | y) (x' | y') hlt
    · exact hX2 x x' (Sum.inl_lt_inl_iff.mp hlt)
    · exact False.elim (Sum.not_inr_lt_inl hlt)
    · exact False.elim (Sum.not_inl_lt_inr hlt)
    · exact hY2 y y' (Sum.inr_lt_inr_iff.mp hlt)
  rw [← hmp.setIntegral_preimage_emb em.measurableEmbedding
    (fun z : (X → ℝ) × (Y → ℝ) ↦ (∏ x : X, Ω (δ₁ x) (z.1 x)) * ∏ y : Y, Ω (δ₂ y) (z.2 y))
    (orderPolytope X ×ˢ orderPolytope Y), hset]
  refine setIntegral_congr_fun (measurableSet_orderPolytope (X ⊕ Y)) fun t _ ↦ ?_
  change (∏ z : X ⊕ Y, Ω (Sum.elim δ₁ δ₂ z) (t z)) =
    (∏ x : X, Ω (δ₁ x) ((em t).1 x)) * ∏ y : Y, Ω (δ₂ y) ((em t).2 y)
  rw [Fintype.prod_sum_type]; rfl

private def optionFunMeasurableEquiv (X : Type*) : (Option X → ℝ) ≃ᵐ (X → ℝ) × ℝ :=
  MeasurableEquiv.piOptionEquivProd (fun _ : Option X ↦ ℝ)

private lemma optionFunMeasurableEquiv_apply (X : Type*) (t : Option X → ℝ) :
    optionFunMeasurableEquiv X t = (fun x ↦ t (some x), t none) := by ext x <;> rfl

private lemma volume_preserving_optionFunMeasurableEquiv (X : Type*) [Fintype X] :
    MeasurePreserving (optionFunMeasurableEquiv X) volume volume := by
  suffices hsymm : MeasurePreserving (optionFunMeasurableEquiv X).symm volume volume from
    hsymm.symm _
  refine ⟨(optionFunMeasurableEquiv X).symm.measurable, ?_⟩
  rw [Measure.volume_eq_prod, volume_pi, volume_pi]
  exact Measure.pi_map_piOptionEquivProd (fun _ : Option X ↦ (volume : Measure ℝ))

private lemma posetIntegral_option_slice {X L : Type*} [Fintype X] [PartialOrder X]
    (po : PartialOrder (Option X)) (J : ℝ → Set ℝ) (hJ : ∀ r, MeasurableSet (J r)) (u : X)
    (hord : ∀ t : Option X → ℝ, t ∈ @orderPolytope (Option X) po ↔
      (fun x ↦ t (some x)) ∈ orderPolytope X ∧ t none ∈ J (t (some u)))
    (Ω : L → ℝ → ℂ) (δ : Option X → L)
    (hint : IntegrableOn (fun t : Option X → ℝ ↦ ∏ o : Option X, Ω (δ o) (t o))
      (@orderPolytope (Option X) po)) :
    @posetIntegral (Option X) L _ po Ω δ =
      ∫ t in orderPolytope X, (∫ s in J (t u), Ω (δ none) s) * ∏ x : X, Ω (δ (some x)) (t x) := by
  let S_opt : Set (Option X → ℝ) := @orderPolytope (Option X) po
  let S_prod : Set ((X → ℝ) × ℝ) := {p | p.1 ∈ orderPolytope X ∧ p.2 ∈ J (p.1 u)}
  let em := optionFunMeasurableEquiv X
  have hmp : MeasurePreserving em volume volume := volume_preserving_optionFunMeasurableEquiv X
  have hpre : em ⁻¹' S_prod = S_opt := Set.ext fun t ↦ (hord t).symm
  let G : (X → ℝ) × ℝ → ℂ :=
    S_prod.indicator (fun q ↦ Ω (δ none) q.2 * ∏ x : X, Ω (δ (some x)) (q.1 x))
  have hcomp : S_opt.indicator (fun r : Option X → ℝ ↦ ∏ o : Option X, Ω (δ o) (r o)) =
      fun t : Option X → ℝ ↦ G (em t) := by
    ext r; by_cases hr : r ∈ S_opt
    · have hmem : em r ∈ S_prod := by rwa [← mem_preimage, hpre]
      rw [Set.indicator_of_mem hr]; change _ = S_prod.indicator _ (em r)
      rw [Set.indicator_of_mem hmem, Fintype.prod_option, optionFunMeasurableEquiv_apply]
    · have hnmem : em r ∉ S_prod := by rwa [← mem_preimage, hpre]
      rw [Set.indicator_of_notMem hr]; change _ = S_prod.indicator _ (em r)
      rw [Set.indicator_of_notMem hnmem]
  have hS_opt_meas : MeasurableSet S_opt := @measurableSet_orderPolytope (Option X) po _
  have hG_int : Integrable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcomp_int : Integrable (fun t : Option X → ℝ ↦ G (em t)) volume := by
      rw [← hcomp, integrable_indicator_iff hS_opt_meas]; exact hint
    exact (hmp.integrable_comp_emb em.measurableEmbedding).mp hcomp_int
  change ∫ t in S_opt, (∏ o : Option X, Ω (δ o) (t o)) = _
  rw [← integral_indicator hS_opt_meas, hcomp, hmp.integral_comp em.measurableEmbedding,
    Measure.volume_eq_prod, integral_prod G hG_int,
    ← integral_indicator (measurableSet_orderPolytope X)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
  by_cases ht : t ∈ orderPolytope X
  · rw [Set.indicator_of_mem ht]
    have hslice : (fun s : ℝ ↦ G (t, s)) =
        (J (t u)).indicator (fun s ↦ Ω (δ none) s * ∏ x : X, Ω (δ (some x)) (t x)) := by
      ext s; by_cases hs : s ∈ J (t u)
      · rw [show G (t, s) = S_prod.indicator _ (t, s) from rfl,
          Set.indicator_of_mem (⟨ht, hs⟩ : (t, s) ∈ S_prod), Set.indicator_of_mem hs]
      · rw [show G (t, s) = S_prod.indicator _ (t, s) from rfl,
          Set.indicator_of_notMem (fun h : (t, s) ∈ S_prod ↦ hs h.2), Set.indicator_of_notMem hs]
    rw [hslice, integral_indicator (hJ (t u)), integral_mul_const]
  · rw [Set.indicator_of_notMem ht]
    have hslice : ∀ s : ℝ, G (t, s) = 0 := fun s ↦
      Set.indicator_of_notMem (fun h : (t, s) ∈ S_prod ↦ ht h.1) _
    simp only [hslice, integral_zero]

/-- Partial order on `Option X` adjoining `none` as a fresh minimal element strictly below the
principal filter $\{x \in X \mid u \le x\}$ generated by $u \in X$. -/
@[instance_reducible]
def optionMinOrder {X : Type*} [PartialOrder X] (u : X) : PartialOrder (Option X) where
  le | none, none => True | none, some x => u ≤ x | some _, none => False | some x, some y => x ≤ y
  lt | none, none => False | none, some x => u ≤ x | some _, none => False | some x, some y => x < y
  le_refl | none => trivial | some _ => le_rfl
  le_trans
    | none, none, none => fun _ _ ↦ trivial | none, none, some _ => fun _ h ↦ h
    | none, some _, none => fun _ h ↦ False.elim h
    | none, some _, some _ => fun h₁ h₂ ↦ h₁.trans h₂ | some _, none, _ => fun h _ ↦ False.elim h
    | some _, some _, none => fun _ h ↦ False.elim h
    | some _, some _, some _ => fun h₁ h₂ ↦ h₁.trans h₂
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> simp [lt_iff_le_not_ge]
  le_antisymm
    | none, none => fun _ _ ↦ rfl | none, some _ => fun _ h ↦ False.elim h
    | some _, none => fun h _ ↦ False.elim h
    | some _, some _ => fun h₁ h₂ ↦ congrArg some (h₁.antisymm h₂)

lemma optionMinOrder_le_none_none {X : Type*} [PartialOrder X] (u : X) :
    @LE.le (Option X) (optionMinOrder u).toLE none none := trivial

@[simp] lemma optionMinOrder_le_none_some {X : Type*} [PartialOrder X] (u x : X) :
    @LE.le (Option X) (optionMinOrder u).toLE none (some x) ↔ u ≤ x := Iff.rfl

@[simp] lemma optionMinOrder_not_le_some_none {X : Type*} [PartialOrder X] (u x : X) :
    ¬ @LE.le (Option X) (optionMinOrder u).toLE (some x) none := id

@[simp] lemma optionMinOrder_le_some_some {X : Type*} [PartialOrder X] (u x y : X) :
    @LE.le (Option X) (optionMinOrder u).toLE (some x) (some y) ↔ x ≤ y := Iff.rfl

@[simp] lemma optionMinOrder_lt_none_some {X : Type*} [PartialOrder X] (u x : X) :
    @LT.lt (Option X) (optionMinOrder u).toLT none (some x) ↔ u ≤ x := Iff.rfl

@[simp] lemma optionMinOrder_lt_some_some {X : Type*} [PartialOrder X] (u x y : X) :
    @LT.lt (Option X) (optionMinOrder u).toLT (some x) (some y) ↔ x < y := Iff.rfl

/-- **Minimal-Vertex Peeling (Fubini)**: on `(Option X, optionMinOrder u)`, integrating out the
fresh minimal vertex `none` (whose coordinate satisfies $t_u < t_{\mathrm{none}} < 1$) yields
$\int_{t \in \Delta_X} \left(\int_{t_u}^1 \Omega(\delta(\mathrm{none}))(s)\,ds\right)
\prod_{x \in X} \Omega(\delta(\mathrm{some}\,x))(t_x)\,dt$. -/
theorem posetIntegral_option_min {X L : Type*} [Fintype X] [PartialOrder X] (u : X)
    (Ω : L → ℝ → ℂ) (δ : Option X → L)
    (hint : IntegrableOn (fun t : Option X → ℝ ↦ ∏ o : Option X, Ω (δ o) (t o))
      (@orderPolytope (Option X) (optionMinOrder u))) :
    @posetIntegral (Option X) L _ (optionMinOrder u) Ω δ =
      ∫ t in orderPolytope X,
        (∫ s in Set.Ioo (t u) 1, Ω (δ none) s) * ∏ x : X, Ω (δ (some x)) (t x) := by
  refine posetIntegral_option_slice (optionMinOrder u) (fun r ↦ Set.Ioo r 1)
    (fun _ ↦ measurableSet_Ioo) u (fun t ↦ ?_) Ω δ hint
  change ((∀ o, t o ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ o₁ o₂, @LT.lt (Option X) (optionMinOrder u).toLT o₂ o₁ → t o₁ < t o₂) ↔
    (fun x ↦ t (some x)) ∈ orderPolytope X ∧ t none ∈ Set.Ioo (t (some u)) 1
  rw [mem_orderPolytope_iff, mem_Ioo]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun x ↦ h1 (some x), fun x y hlt ↦ h2 (some x) (some y) hlt⟩,
      h2 (some u) none le_rfl, (h1 none).2⟩,
    fun ⟨⟨hX1, hX2⟩, htu, ht1⟩ ↦ ⟨by rintro (_ | x); exacts [⟨(hX1 u).1.trans htu, ht1⟩, hX1 x],
      ?_⟩⟩
  rintro (_ | x) (_ | y) hlt
  · exact False.elim hlt
  · exact False.elim hlt
  · exact (antitone_of_mem_orderPolytope ⟨hX1, hX2⟩ hlt).trans_lt htu
  · exact hX2 x y hlt

/-- Explicit complex power integral over $(y, 1)$ for minimal-vertex peeling with weight $n \ge 1$:
$\int_y^1 n s^{n - 1}\,ds = 1 - y^n$ whenever $y \le 1$. -/
theorem integral_Ioo_natCast_mul_pow {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ≤ 1) :
    (∫ s in Set.Ioo y 1, (n : ℂ) * (s : ℂ) ^ (n - 1)) = 1 - (y : ℂ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hcast : (fun s : ℝ ↦ ((m + 1 : ℕ) : ℂ) * (s : ℂ) ^ m) =
      fun s : ℝ ↦ ((((m + 1 : ℕ) : ℝ) * s ^ m : ℝ) : ℂ) := by ext s; push_cast; rfl
  rw [hcast, integral_complex_ofReal, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hy, intervalIntegral.integral_const_mul, integral_pow]
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hreal : ((m + 1 : ℕ) : ℝ) * ((1 ^ (m + 1) - y ^ (m + 1)) / ((m : ℝ) + 1)) =
      1 - y ^ (m + 1) := by push_cast; rw [one_pow, mul_div_cancel₀ _ hm0]
  rw [hreal]; push_cast; rfl

/-- Partial order on `Option X` adjoining `none` as a fresh maximal element strictly above the
principal ideal $\{x \in X \mid x \le u\}$ generated by $u \in X$. -/
@[instance_reducible]
def optionMaxOrder {X : Type*} [PartialOrder X] (u : X) : PartialOrder (Option X) where
  le | none, none => True | none, some _ => False | some x, none => x ≤ u | some x, some y => x ≤ y
  lt | none, none => False | none, some _ => False | some x, none => x ≤ u | some x, some y => x < y
  le_refl | none => trivial | some _ => le_rfl
  le_trans
    | none, none, none => fun _ _ ↦ trivial | none, none, some _ => fun _ h ↦ False.elim h
    | none, some _, _ => fun h _ ↦ False.elim h | some _, none, none => fun h _ ↦ h
    | some _, none, some _ => fun _ h ↦ False.elim h
    | some _, some _, none => fun h₁ h₂ ↦ h₁.trans h₂
    | some _, some _, some _ => fun h₁ h₂ ↦ h₁.trans h₂
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> simp [lt_iff_le_not_ge]
  le_antisymm
    | none, none => fun _ _ ↦ rfl | none, some _ => fun h _ ↦ False.elim h
    | some _, none => fun _ h ↦ False.elim h
    | some _, some _ => fun h₁ h₂ ↦ congrArg some (h₁.antisymm h₂)

lemma optionMaxOrder_le_none_none {X : Type*} [PartialOrder X] (u : X) :
    @LE.le (Option X) (optionMaxOrder u).toLE none none := trivial

@[simp] lemma optionMaxOrder_not_le_none_some {X : Type*} [PartialOrder X] (u x : X) :
    ¬ @LE.le (Option X) (optionMaxOrder u).toLE none (some x) := id

@[simp] lemma optionMaxOrder_le_some_none {X : Type*} [PartialOrder X] (u x : X) :
    @LE.le (Option X) (optionMaxOrder u).toLE (some x) none ↔ x ≤ u := Iff.rfl

@[simp] lemma optionMaxOrder_le_some_some {X : Type*} [PartialOrder X] (u x y : X) :
    @LE.le (Option X) (optionMaxOrder u).toLE (some x) (some y) ↔ x ≤ y := Iff.rfl

@[simp] lemma optionMaxOrder_lt_some_none {X : Type*} [PartialOrder X] (u x : X) :
    @LT.lt (Option X) (optionMaxOrder u).toLT (some x) none ↔ x ≤ u := Iff.rfl

@[simp] lemma optionMaxOrder_lt_some_some {X : Type*} [PartialOrder X] (u x y : X) :
    @LT.lt (Option X) (optionMaxOrder u).toLT (some x) (some y) ↔ x < y := Iff.rfl

/-- **Maximal-Vertex Peeling (Fubini)**: on `(Option X, optionMaxOrder u)`, integrating out the
fresh maximal vertex `none` (whose coordinate satisfies $0 < t_{\mathrm{none}} < t_u$) yields
$\int_{t \in \Delta_X} \left(\int_0^{t_u} \Omega(\delta(\mathrm{none}))(s)\,ds\right)
\prod_{x \in X} \Omega(\delta(\mathrm{some}\,x))(t_x)\,dt$. -/
theorem posetIntegral_option_max {X L : Type*} [Fintype X] [PartialOrder X] (u : X)
    (Ω : L → ℝ → ℂ) (δ : Option X → L)
    (hint : IntegrableOn (fun t : Option X → ℝ ↦ ∏ o : Option X, Ω (δ o) (t o))
      (@orderPolytope (Option X) (optionMaxOrder u))) :
    @posetIntegral (Option X) L _ (optionMaxOrder u) Ω δ =
      ∫ t in orderPolytope X,
        (∫ s in Set.Ioo 0 (t u), Ω (δ none) s) * ∏ x : X, Ω (δ (some x)) (t x) := by
  refine posetIntegral_option_slice (optionMaxOrder u) (fun r ↦ Set.Ioo 0 r)
    (fun _ ↦ measurableSet_Ioo) u (fun t ↦ ?_) Ω δ hint
  change ((∀ o, t o ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ o₁ o₂, @LT.lt (Option X) (optionMaxOrder u).toLT o₂ o₁ → t o₁ < t o₂) ↔
    (fun x ↦ t (some x)) ∈ orderPolytope X ∧ t none ∈ Set.Ioo 0 (t (some u))
  rw [mem_orderPolytope_iff, mem_Ioo]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun x ↦ h1 (some x), fun x y hlt ↦ h2 (some x) (some y) hlt⟩,
      (h1 none).1, h2 none (some u) le_rfl⟩,
    fun ⟨⟨hX1, hX2⟩, ht0, htu⟩ ↦ ⟨by rintro (_ | x); exacts [⟨ht0, htu.trans (hX1 u).2⟩, hX1 x],
      ?_⟩⟩
  rintro (_ | x) (_ | y) hlt
  · exact False.elim hlt
  · exact htu.trans_le (antitone_of_mem_orderPolytope ⟨hX1, hX2⟩ hlt)
  · exact False.elim hlt
  · exact hX2 x y hlt

end SumAndOptionPeeling

/-! ### 4. Canonical MPL and MMV Poset Forms and Admissible Integrability -/

section CanonicalForms

/-- Canonical $(r + 1)$-poset multiple polylogarithm 1-form density:
$\omega_\varepsilon(t) = 1 / t$ for $\varepsilon = 0$, and
$\omega_\varepsilon(t) = \varepsilon / (1 - \varepsilon t)$ for $\varepsilon \ne 0$. -/
noncomputable def mplPosetForm (ε : ℂ) (t : ℝ) : ℂ :=
  if ε = 0 then 1 / (t : ℂ) else ε / (1 - ε * (t : ℂ))

/-- Definitional characterization of `MultipleZeta.mplPosetForm`. -/
theorem mplPosetForm_def (ε : ℂ) (t : ℝ) :
    mplPosetForm ε t = if ε = 0 then 1 / (t : ℂ) else ε / (1 - ε * (t : ℂ)) := rfl

@[simp, grind =]
lemma mplPosetForm_zero (t : ℝ) : mplPosetForm 0 t = 1 / (t : ℂ) := by simp [mplPosetForm]

@[simp]
lemma mplPosetForm_of_ne_zero {ε : ℂ} (hε : ε ≠ 0) (t : ℝ) :
    mplPosetForm ε t = ε / (1 - ε * (t : ℂ)) := by simp [mplPosetForm, hε]

/-- Canonical $3$-poset multiple mixed value 1-form density on $\{-1, 0, 1\} \subseteq \mathbb{Z}$:
$\Omega_0(t) = 1 / t$, $\Omega_{-1}(t) = 2 / (1 - t^2)$, and
$\Omega_\varepsilon(t) = 2 t / (1 - t^2)$ for $\varepsilon \notin \{0, -1\}$. -/
noncomputable def mmvPosetForm (ε : ℤ) (t : ℝ) : ℂ :=
  if ε = 0 then 1 / (t : ℂ)
  else if ε = -1 then 2 / (1 - (t : ℂ) ^ 2)
  else 2 * (t : ℂ) / (1 - (t : ℂ) ^ 2)

/-- Definitional characterization of `MultipleZeta.mmvPosetForm`. -/
theorem mmvPosetForm_def (ε : ℤ) (t : ℝ) :
    mmvPosetForm ε t =
      if ε = 0 then 1 / (t : ℂ)
      else if ε = -1 then 2 / (1 - (t : ℂ) ^ 2)
      else 2 * (t : ℂ) / (1 - (t : ℂ) ^ 2) := rfl

@[simp, grind =]
lemma mmvPosetForm_zero (t : ℝ) : mmvPosetForm 0 t = 1 / (t : ℂ) := by simp [mmvPosetForm]

@[simp, grind =]
lemma mmvPosetForm_neg_one (t : ℝ) : mmvPosetForm (-1) t = 2 / (1 - (t : ℂ) ^ 2) := by
  simp [mmvPosetForm]

@[simp, grind =]
lemma mmvPosetForm_one (t : ℝ) : mmvPosetForm 1 t = 2 * (t : ℂ) / (1 - (t : ℂ) ^ 2) := by
  simp [mmvPosetForm]

private lemma integrableOn_Ioo_rpow_mul_one_sub_rpow {a b : ℝ}
    (ha : -1 < a) (ha0 : a ≤ 0) (hb : -1 < b) (hb0 : b ≤ 0) :
    IntegrableOn (fun u : ℝ ↦ u ^ a * (1 - u) ^ b) (Set.Ioo (0 : ℝ) 1) := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ a) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have h2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ b) volume 0 1 := by
    simpa only [sub_zero, sub_self] using
      (intervalIntegral.intervalIntegrable_rpow' hb (a := 0) (b := 1)).symm.comp_sub_left 1
  have hsum : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) * u ^ a + (2 : ℝ) * (1 - u) ^ b)
      (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((h1.const_mul 2).add (h2.const_mul 2))
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ a * (1 - u) ^ b) (Set.Ioo (0 : ℝ) 1) :=
    (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hu.1.ne').mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦
        Or.inl (sub_pos.mpr hu.2).ne')
  have hrpow_le_two : ∀ {v r : ℝ}, 1 / 2 ≤ v → -1 < r → r ≤ 0 → v ^ r ≤ 2 :=
    fun {v r} hv hr1 hr0 ↦
      calc v ^ r ≤ (1 / 2 : ℝ) ^ r := Real.rpow_le_rpow_of_nonpos (by norm_num) hv hr0
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hr1.le
        _ = 2 := by norm_num
  refine hsum.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu1⟩
  have hpos1 : 0 ≤ u ^ a := Real.rpow_nonneg hu0.le a
  have hpos2 : 0 ≤ (1 - u) ^ b := Real.rpow_nonneg (sub_pos.mpr hu1).le b
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos1 hpos2)]
  rcases le_total u (1 / 2 : ℝ) with hle | hge
  · have := hrpow_le_two (by linarith : 1 / 2 ≤ 1 - u) hb hb0; nlinarith
  · have := hrpow_le_two hge ha ha0; nlinarith

private lemma exists_lt_isMax {X : Type*} [Finite X] [PartialOrder X] {x : X} (hx : ¬ IsMax x) :
    ∃ M : X, x < M ∧ IsMax M := by
  obtain ⟨y, hxy⟩ := not_isMax_iff.mp hx
  obtain ⟨M, hyM, hM⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ : X ↦ True) y trivial
  exact ⟨M, hxy.trans_le hyM, minimal_true (α := Xᵒᵈ).mp hM⟩

private lemma exists_lt_isMin {X : Type*} [Finite X] [PartialOrder X] {x : X} (hx : ¬ IsMin x) :
    ∃ m : X, m < x ∧ IsMin m := by
  obtain ⟨y, hyx⟩ := not_isMin_iff.mp hx
  obtain ⟨m, hmy, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : X ↦ True) y trivial
  exact ⟨m, hmy.trans_lt hyx, minimal_true.mp hm⟩

private lemma endpoint_exp_bounds {X : Type*} [Fintype X] [DecidableEq X]
    {P : X → Prop} [DecidablePred P] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hNη : (Fintype.card X : ℝ) * η < 1) (next : {x : X // ¬ P x} → X)
    (hnext : ∀ x, P (next x)) (w : X) :
    -1 < ((if P w then 0 else -1 + η) + ∑ x : {x : X // ¬ P x}, if next x = w then -η else 0) ∧
      ((if P w then 0 else -1 + η) + ∑ x : {x : X // ¬ P x}, if next x = w then -η else 0) ≤ 0 := by
  by_cases hw : P w
  · have hsum_ge : -((Fintype.card X : ℝ) * η) ≤
        ∑ x : {x : X // ¬ P x}, if next x = w then -η else 0 :=
      calc -((Fintype.card X : ℝ) * η) ≤ -((Fintype.card {x : X // ¬ P x} : ℝ) * η) := by
              gcongr; exact_mod_cast Fintype.card_subtype_le _
        _ = ∑ _x : {x : X // ¬ P x}, (-η) := by simp [mul_comm]
        _ ≤ ∑ x : {x : X // ¬ P x}, if next x = w then -η else 0 :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> linarith
    have hsum_le : (∑ x : {x : X // ¬ P x}, if next x = w then -η else 0) ≤ 0 :=
      Finset.sum_nonpos fun _ _ ↦ by split_ifs <;> linarith
    simp only [hw, ↓reduceIte, zero_add]; exact ⟨by linarith, hsum_le⟩
  · have hsum_zero : (∑ x : {x : X // ¬ P x}, if next x = w then -η else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [show next x ≠ w from fun heq ↦ hw (heq ▸ hnext x)]
    simp only [hw, ↓reduceIte, hsum_zero, add_zero]; exact ⟨by linarith, by linarith⟩

private lemma prod_endpoint_rpow_bound {X : Type*} [Fintype X] [DecidableEq X]
    {P : X → Prop} [DecidablePred P] (p : X → ℝ) (hp : ∀ w, 0 < p w) {η : ℝ} (hη : 0 < η)
    (next : {x : X // ¬ P x} → X) (hnext_le : ∀ x : {x : X // ¬ P x}, p (next x) ≤ p x.val) :
    ∏ x : X, (if P x then (1 : ℝ) else (p x)⁻¹) ≤
      ∏ w : X, p w ^ ((if P w then 0 else -1 + η) +
        ∑ x : {x : X // ¬ P x}, if next x = w then -η else 0) := by
  have hinv : ∀ x : {x : X // ¬ P x}, (p x.val)⁻¹ ≤ p x.val ^ (-1 + η) * p (next x) ^ (-η) :=
    fun x ↦
    calc (p x.val)⁻¹ = p x.val ^ ((-1 + η) + (-η)) := by ring_nf; rw [Real.rpow_neg_one]
      _ = p x.val ^ (-1 + η) * p x.val ^ (-η) := Real.rpow_add (hp x.val) _ _
      _ ≤ p x.val ^ (-1 + η) * p (next x) ^ (-η) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hp (next x)) (hnext_le x) (by linarith))
          (Real.rpow_nonneg (hp x.val).le _)
  have hsub_prod : ∀ q : X → ℝ,
      (∏ w : X, if P w then (1 : ℝ) else q w) = ∏ x : {x : X // ¬ P x}, q x.val := fun q ↦ by
    rw [← Fintype.prod_subtype_mul_prod_subtype P (fun w ↦ if P w then (1 : ℝ) else q w)]
    have h1 : (∏ i : {w : X // P w}, (if P i.val then (1 : ℝ) else q i.val)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [i.property]
    have h2 : (∏ i : {w : X // ¬ P w}, (if P i.val then (1 : ℝ) else q i.val)) =
        ∏ i : {w : X // ¬ P w}, q i.val := Finset.prod_congr rfl fun i _ ↦ by simp [i.property]
    rw [h1, h2, one_mul]
  have hprod_mid : (∏ w : X, p w ^ (if P w then (0 : ℝ) else -1 + η)) =
      ∏ x : {x : X // ¬ P x}, p x.val ^ (-1 + η) := by
    rw [← hsub_prod (fun w ↦ p w ^ (-1 + η))]
    exact Finset.prod_congr rfl fun w _ ↦ by by_cases hw : P w <;> simp [hw]
  have hprod_next : (∏ w : X, p w ^ (∑ x : {x : X // ¬ P x}, if next x = w then -η else 0)) =
      ∏ x : {x : X // ¬ P x}, p (next x) ^ (-η) := by
    trans (∏ w : X, ∏ x : {x : X // ¬ P x}, p w ^ (if next x = w then -η else (0 : ℝ)))
    · exact Finset.prod_congr rfl fun w _ ↦ Real.rpow_sum_of_pos (hp w) _ _
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (next x))]; simp only [↓reduceIte]
      have herase : (∏ w ∈ Finset.univ.erase (next x),
          p w ^ (if next x = w then -η else (0 : ℝ))) = 1 :=
        Finset.prod_eq_one fun w hw ↦ by simp [(Finset.ne_of_mem_erase hw).symm]
      rw [herase, one_mul]
  calc ∏ x : X, (if P x then (1 : ℝ) else (p x)⁻¹)
      = ∏ x : {x : X // ¬ P x}, (p x.val)⁻¹ := hsub_prod _
    _ ≤ ∏ x : {x : X // ¬ P x}, (p x.val ^ (-1 + η) * p (next x) ^ (-η)) :=
        Finset.prod_le_prod₀ (fun x _ ↦ inv_nonneg.mpr (hp x.val).le) fun x _ ↦ hinv x
    _ = (∏ w : X, p w ^ (if P w then (0 : ℝ) else -1 + η)) *
          ∏ w : X, p w ^ (∑ x : {x : X // ¬ P x}, if next x = w then -η else 0) := by
        rw [Finset.prod_mul_distrib, hprod_mid, hprod_next]
    _ = ∏ w : X, p w ^ ((if P w then 0 else -1 + η) +
          ∑ x : {x : X // ¬ P x}, if next x = w then -η else 0) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun w _ ↦ (Real.rpow_add (hp w) _ _).symm

/-- General endpoint-singularity redistribution criterion for finite poset integrals: if each
vertex weight `f x` is continuous on `(0, 1)` and satisfies $O(u^{-1})$ (when non-maximal) and
$O((1 - u)^{-1})$ (when non-minimal) endpoint bounds, then `∏ x, f x (t x)` is integrable on
`orderPolytope X`. -/
theorem integrableOn_orderPolytope_of_endpoint_bounds {X : Type*} [Fintype X] [PartialOrder X]
    {f : X → ℝ → ℂ} (hcont : ∀ x, ContinuousOn (f x) (Set.Ioo (0 : ℝ) 1))
    (hbdd : ∀ x, ∃ C ≥ (0 : ℝ), ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (IsMax x → IsMin x → ‖f x u‖ ≤ C) ∧
      (IsMax x → ¬ IsMin x → ‖f x u‖ ≤ C * (1 - u)⁻¹) ∧
      (¬ IsMax x → IsMin x → ‖f x u‖ ≤ C * u⁻¹) ∧
      (¬ IsMax x → ¬ IsMin x → ‖f x u‖ ≤ C * u⁻¹ * (1 - u)⁻¹)) :
    IntegrableOn (fun t : X → ℝ ↦ ∏ x : X, f x (t x)) (orderPolytope X) := by
  classical
  have hbdd' : ∀ x, ∃ C ≥ (0 : ℝ), ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖f x u‖ ≤ C * (if IsMax x then 1 else u⁻¹) * (if IsMin x then 1 else (1 - u)⁻¹) := fun x ↦ by
    obtain ⟨C, hC0, hC⟩ := hbdd x
    refine ⟨C, hC0, fun u hu ↦ ?_⟩
    by_cases hmax : IsMax x <;> by_cases hmin : IsMin x
    · simpa [hmax, hmin] using (hC u hu).1 hmax hmin
    · simpa [hmax, hmin] using (hC u hu).2.1 hmax hmin
    · simpa [hmax, hmin] using (hC u hu).2.2.1 hmax hmin
    · simpa [hmax, hmin] using (hC u hu).2.2.2 hmax hmin
  choose C hC0 hCf using hbdd'
  choose M hM_lt hM_max using fun x : {x : X // ¬ IsMax x} ↦ exists_lt_isMax x.property
  choose m hm_lt hm_min using fun x : {x : X // ¬ IsMin x} ↦ exists_lt_isMin x.property
  let N : ℝ := Fintype.card X
  let η : ℝ := 1 / (2 * (N + 1))
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hNη : N * η < 1 := by dsimp only [η]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
  let a : X → ℝ := fun w ↦
    (if IsMax w then 0 else -1 + η) + ∑ x : {x : X // ¬ IsMax x}, if M x = w then -η else 0
  let b : X → ℝ := fun w ↦
    (if IsMin w then 0 else -1 + η) + ∑ x : {x : X // ¬ IsMin x}, if m x = w then -η else 0
  have ha_b := endpoint_exp_bounds (P := IsMax) hη_pos hη_lt1 hNη M hM_max
  have hb_b := endpoint_exp_bounds (P := IsMin) hη_pos hη_lt1 hNη m hm_min
  let g : X → ℝ → ℝ := fun w u ↦ C w * (u ^ a w * (1 - u) ^ b w)
  have hg_int : ∀ w, Integrable (g w) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun w ↦
    (integrableOn_Ioo_rpow_mul_one_sub_rpow (ha_b w).1 (ha_b w).2
      (hb_b w).1 (hb_b w).2).const_mul (C w)
  have hcube_int : IntegrableOn (fun t : X → ℝ ↦ ∏ w : X, g w (t w))
      (Set.univ.pi fun _ : X ↦ Set.Ioo (0 : ℝ) 1) := by
    unfold IntegrableOn
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod hg_int
  have hdom : IntegrableOn (fun t : X → ℝ ↦ ∏ w : X, g w (t w)) (orderPolytope X) :=
    hcube_int.mono_set fun t ht x _ ↦ ht.1 x
  have hmeas : AEStronglyMeasurable (fun t : X → ℝ ↦ ∏ x : X, f x (t x))
      (volume.restrict (orderPolytope X)) :=
    (continuousOn_finsetProd Finset.univ fun x _ ↦
      (hcont x).comp (continuous_apply x).continuousOn fun t (ht : t ∈ orderPolytope X) ↦
        ht.1 x).aestronglyMeasurable (measurableSet_orderPolytope X)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_orderPolytope X)] with t ht
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x _ ↦ hCf x (t x) (ht.1 x)).trans ?_
  simp only [g, Finset.prod_mul_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_) (Finset.prod_nonneg fun x _ ↦ hC0 x)
  · exact prod_endpoint_rpow_bound (P := IsMax) t (fun w ↦ (ht.1 w).1) hη_pos M
      fun x ↦ (ht.2 (M x) x.val (hM_lt x)).le
  · exact prod_endpoint_rpow_bound (P := IsMin) (fun w ↦ 1 - t w)
      (fun w ↦ sub_pos.mpr (ht.1 w).2) hη_pos m
      fun x ↦ sub_le_sub_left (ht.2 x.val (m x) (hm_lt x)).le 1
  · exact Finset.prod_nonneg fun w _ ↦ by split_ifs <;> positivity [(ht.1 w).2]
  · exact Finset.prod_nonneg fun w _ ↦ Real.rpow_nonneg (ht.1 w).1.le _

private lemma one_sub_mul_ofReal_ne_zero {ε : ℂ} (hnorm : ‖ε‖ ≤ 1) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 1 - ε * (u : ℂ) ≠ 0 := fun h0 ↦ by
  have heq : (1 : ℂ) = ε * (u : ℂ) := sub_eq_zero.mp h0
  have h1 : ‖ε * (u : ℂ)‖ = 1 := by rw [← heq, norm_one]
  rw [norm_mul, Complex.norm_of_nonneg hu.1.le] at h1
  nlinarith [norm_nonneg ε, hu.1, hu.2]

private lemma norm_mplPosetForm_le_of_ne_one {ε : ℂ} (hnorm : ‖ε‖ ≤ 1) (hne0 : ε ≠ 0)
    (hne1 : ε ≠ 1) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖mplPosetForm ε u‖ ≤ (1 - max 0 ε.re)⁻¹ := by
  have hre_lt : ε.re < 1 :=
    lt_of_le_of_ne ((Complex.re_le_norm ε).trans hnorm) fun hre1 ↦ hne1 <| by
      have hsq : ε.re * ε.re + ε.im * ε.im ≤ 1 := by
        simpa only [Complex.normSq_apply, sq_le_one_iff₀ (norm_nonneg ε)] using
          (Complex.normSq_eq_norm_sq ε).trans_le (pow_le_one₀ (norm_nonneg ε) hnorm)
      have him0 : ε.im = 0 := by nlinarith
      exact Complex.ext hre1 (him0.trans Complex.one_im.symm)
  have hpos : 0 < 1 - max 0 ε.re := sub_pos.mpr (max_lt zero_lt_one hre_lt)
  have hden : 1 - max 0 ε.re ≤ ‖1 - ε * (u : ℂ)‖ :=
    calc 1 - max 0 ε.re ≤ 1 - max 0 ε.re * u := by nlinarith [le_max_left (0 : ℝ) ε.re, hu.2]
      _ ≤ 1 - ε.re * u := by nlinarith [le_max_right (0 : ℝ) ε.re, hu.1]
      _ = (1 - ε * (u : ℂ)).re := by simp
      _ ≤ ‖1 - ε * (u : ℂ)‖ := Complex.re_le_norm _
  rw [mplPosetForm_of_ne_zero hne0, norm_div]
  exact (div_le_div_of_nonneg_right hnorm (norm_nonneg _)).trans
    ((one_div _).trans_le (inv_anti₀ hpos hden))

/-- **Admissible MPL Poset Integrability**: on any finite partially ordered set $X$, if
$\|\delta(x)\| \le 1$ for all $x \in X$, $\delta(x) \ne 1$ at every minimal element, and
$\delta(x) \ne 0$ at every maximal element, then $\prod_{x \in X} \omega_{\delta(x)}(t_x)$ is
integrable on `orderPolytope X`. -/
theorem integrableOn_mplPosetForm_orderPolytope {X : Type*} [Fintype X] [PartialOrder X]
    {δ : X → ℂ} (hnorm : ∀ x, ‖δ x‖ ≤ 1)
    (hmin : ∀ x, IsMin x → δ x ≠ 1) (hmax : ∀ x, IsMax x → δ x ≠ 0) :
    IntegrableOn (fun t : X → ℝ ↦ ∏ x : X, mplPosetForm (δ x) (t x)) (orderPolytope X) := by
  refine integrableOn_orderPolytope_of_endpoint_bounds (fun x ↦ ?_) fun x ↦ ?_
  · by_cases h0 : δ x = 0
    · rw [show mplPosetForm (δ x) = fun u : ℝ ↦ 1 / (u : ℂ) by ext u; simp [h0]]
      exact continuousOn_const.div Complex.continuous_ofReal.continuousOn
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ Complex.ofReal_ne_zero.mpr hu.1.ne'
    · rw [show mplPosetForm (δ x) = fun u : ℝ ↦ δ x / (1 - δ x * (u : ℂ)) by ext u; simp [h0]]
      exact continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ one_sub_mul_ofReal_ne_zero (hnorm x) hu
  · by_cases h0 : δ x = 0
    · refine ⟨1, zero_le_one, fun u hu ↦ ?_⟩
      have hnorm0 : ‖mplPosetForm (δ x) u‖ = u⁻¹ := by
        rw [h0, mplPosetForm_zero, norm_div, norm_one, Complex.norm_of_nonneg hu.1.le, one_div]
      exact ⟨fun hx _ ↦ False.elim (hmax x hx h0), fun hx _ ↦ False.elim (hmax x hx h0),
        fun _ _ ↦ by rw [hnorm0, one_mul], fun _ _ ↦ by
          rw [hnorm0, one_mul]
          exact le_mul_of_one_le_right (inv_nonneg.mpr hu.1.le)
            ((one_le_inv₀ (sub_pos.mpr hu.2)).mpr (by linarith [hu.1]))⟩
    · by_cases h1 : δ x = 1
      · refine ⟨1, zero_le_one, fun u hu ↦ ?_⟩
        have hnorm1 : ‖mplPosetForm (δ x) u‖ = (1 - u)⁻¹ := by
          have hsub : (1 : ℂ) - 1 * (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
          rw [h1, mplPosetForm_of_ne_zero one_ne_zero, norm_div, norm_one, hsub,
            Complex.norm_of_nonneg (sub_pos.mpr hu.2).le, one_div]
        exact ⟨fun _ hxmin ↦ False.elim (hmin x hxmin h1), fun _ _ ↦ by rw [hnorm1, one_mul],
          fun _ hxmin ↦ False.elim (hmin x hxmin h1), fun _ _ ↦ by
            rw [hnorm1, one_mul]
            exact le_mul_of_one_le_left (inv_nonneg.mpr (sub_pos.mpr hu.2).le)
              ((one_le_inv₀ hu.1).mpr hu.2.le)⟩
      · refine ⟨(1 - max 0 (δ x).re)⁻¹, (norm_nonneg _).trans
          (norm_mplPosetForm_le_of_ne_one (hnorm x) h0 h1
            (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)), fun u hu ↦ ?_⟩
        have hb := norm_mplPosetForm_le_of_ne_one (hnorm x) h0 h1 hu
        have hC0 : 0 ≤ (1 - max 0 (δ x).re)⁻¹ := (norm_nonneg _).trans hb
        have h1u : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).mpr hu.2.le
        have h1sub : 1 ≤ (1 - u)⁻¹ := (one_le_inv₀ (sub_pos.mpr hu.2)).mpr (by linarith [hu.1])
        exact ⟨fun _ _ ↦ hb, fun _ _ ↦ hb.trans (le_mul_of_one_le_right hC0 h1sub),
          fun _ _ ↦ hb.trans (le_mul_of_one_le_right hC0 h1u),
          fun _ _ ↦ hb.trans ((le_mul_of_one_le_right hC0 h1u).trans
            (le_mul_of_one_le_right (mul_nonneg hC0 (inv_nonneg.mpr hu.1.le)) h1sub))⟩

/-- **Admissible MMV Poset Integrability**: on any finite partially ordered set $X$, if
$\delta(x) \in \{-1, 0, 1\}$ for all $x \in X$, $\delta(x) = 0$ at every minimal element, and
$\delta(x) \ne 0$ at every maximal element, then $\prod_{x \in X} \Omega_{\delta(x)}(t_x)$ is
integrable on `orderPolytope X`. -/
theorem integrableOn_mmvPosetForm_orderPolytope {X : Type*} [Fintype X] [PartialOrder X]
    {δ : X → ℤ} (hmem : ∀ x, δ x ∈ ({-1, 0, 1} : Set ℤ))
    (hmin : ∀ x, IsMin x → δ x = 0) (hmax : ∀ x, IsMax x → δ x ≠ 0) :
    IntegrableOn (fun t : X → ℝ ↦ ∏ x : X, mmvPosetForm (δ x) (t x)) (orderPolytope X) := by
  have h1_sub_sq : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
    intro u hu h0
    have hcast : (1 : ℂ) - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_eq_zero] at h0; nlinarith [hu.1, hu.2]
  refine integrableOn_orderPolytope_of_endpoint_bounds (fun x ↦ ?_) fun x ↦ ?_
  · have hx := hmem x; simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with hneg1 | h0 | h1
    · rw [show mmvPosetForm (δ x) = fun u : ℝ ↦ 2 / (1 - (u : ℂ) ^ 2) by ext u; simp [hneg1]]
      exact continuousOn_const.div
        (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.pow 2))
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ h1_sub_sq hu
    · rw [show mmvPosetForm (δ x) = fun u : ℝ ↦ 1 / (u : ℂ) by ext u; simp [h0]]
      exact continuousOn_const.div Complex.continuous_ofReal.continuousOn
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ Complex.ofReal_ne_zero.mpr hu.1.ne'
    · rw [show mmvPosetForm (δ x) = fun u : ℝ ↦ 2 * (u : ℂ) / (1 - (u : ℂ) ^ 2) by
        ext u; simp [h1]]
      exact (continuousOn_const.mul Complex.continuous_ofReal.continuousOn).div
        (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.pow 2))
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ h1_sub_sq hu
  · refine ⟨2, by norm_num, fun u hu ↦ ?_⟩
    have h1u : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).mpr hu.2.le
    have h1sub : 1 ≤ (1 - u)⁻¹ := (one_le_inv₀ (sub_pos.mpr hu.2)).mpr (by linarith [hu.1])
    have hx := hmem x; simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with hneg1 | h0 | h1
    · have hb : ‖mmvPosetForm (δ x) u‖ ≤ 2 * (1 - u)⁻¹ := by
        rw [hneg1, mmvPosetForm_neg_one,
          show (2 : ℂ) / (1 - (u : ℂ) ^ 2) = ((2 / (1 - u ^ 2) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (div_nonneg zero_le_two (by nlinarith [hu.1, hu.2])),
          show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, div_eq_mul_inv, mul_inv]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (inv_nonneg.mpr (sub_pos.mpr hu.2).le)
            ((inv_le_one₀ (by linarith [hu.1])).mpr (by linarith [hu.1]))) zero_le_two
      exact ⟨fun _ hxmin ↦ False.elim (by have := hmin x hxmin; omega), fun _ _ ↦ hb,
        fun _ hxmin ↦ False.elim (by have := hmin x hxmin; omega),
        fun _ _ ↦ hb.trans (by nlinarith [sub_pos.mpr hu.2])⟩
    · have hb : ‖mmvPosetForm (δ x) u‖ ≤ 2 * u⁻¹ := by
        rw [h0, mmvPosetForm_zero, norm_div, norm_one, Complex.norm_of_nonneg hu.1.le, one_div]
        linarith [inv_nonneg.mpr hu.1.le]
      exact ⟨fun hx _ ↦ False.elim (hmax x hx h0), fun hx _ ↦ False.elim (hmax x hx h0),
        fun _ _ ↦ hb, fun _ _ ↦ hb.trans (le_mul_of_one_le_right (by positivity [hu.1]) h1sub)⟩
    · have hb : ‖mmvPosetForm (δ x) u‖ ≤ 2 * (1 - u)⁻¹ := by
        rw [h1, mmvPosetForm_one,
          show 2 * (u : ℂ) / (1 - (u : ℂ) ^ 2) = ((2 * u / (1 - u ^ 2) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (div_nonneg (by linarith [hu.1]) (by nlinarith [hu.1, hu.2])),
          show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, div_eq_mul_inv, mul_inv,
          show 2 * u * ((1 - u)⁻¹ * (1 + u)⁻¹) = 2 * (1 - u)⁻¹ * (u * (1 + u)⁻¹) by ring]
        exact mul_le_of_le_one_right (by positivity [sub_pos.mpr hu.2])
          ((mul_inv_le_iff₀ (by linarith [hu.1])).mpr (by linarith [hu.1]))
      exact ⟨fun _ hxmin ↦ False.elim (by have := hmin x hxmin; omega), fun _ _ ↦ hb,
        fun _ hxmin ↦ False.elim (by have := hmin x hxmin; omega),
        fun _ _ ↦ hb.trans (by nlinarith [sub_pos.mpr hu.2])⟩

@[instance_reducible]
private def boolAntichainOrder : PartialOrder Bool where
  le := Eq
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> simp
  le_antisymm _ _ h _ := h

/-- Concrete `[Nontrivial]` witness of Yamamoto's poset shuffle splitting on the 2-element
antichain `Bool`: the constant-$1$ poset integral over the unit square $(0, 1)^2$ equals $1$ and
splits into two order-isomorphic 2-element chains each of volume $1 / 2$. -/
theorem posetIntegral_bool_antichain_split :
    ∃ (po : PartialOrder Bool) (hft : ¬ @LE.le Bool po.toLE false true)
      (htf : ¬ @LE.le Bool po.toLE true false),
      @posetIntegral Bool Unit _ po (fun _ _ ↦ 1) (fun _ ↦ ()) = 1 ∧
      @posetIntegral Bool Unit _ (@adjoinPartialOrder Bool po false true htf)
        (fun _ _ ↦ 1) (fun _ ↦ ()) = 1 / 2 ∧
      @posetIntegral Bool Unit _ (@adjoinPartialOrder Bool po true false hft)
        (fun _ _ ↦ 1) (fun _ ↦ ()) = 1 / 2 := by
  have hft : ¬ @LE.le Bool boolAntichainOrder.toLE false true := Bool.false_ne_true
  have htf : ¬ @LE.le Bool boolAntichainOrder.toLE true false := Ne.symm Bool.false_ne_true
  have hcube : @orderPolytope Bool boolAntichainOrder =
      Set.univ.pi (fun _ : Bool ↦ Set.Ioo (0 : ℝ) 1) := by
    ext t
    change ((∀ b, t b ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ x y, False → t x < t y) ↔
      t ∈ Set.univ.pi (fun _ : Bool ↦ Set.Ioo (0 : ℝ) 1)
    simp
  have hIoo1 : ∫ _u : ℝ in Set.Ioo (0 : ℝ) 1, (1 : ℂ) = 1 := by simp
  have htotal : @posetIntegral Bool Unit _ boolAntichainOrder (fun _ _ ↦ 1) (fun _ ↦ ()) = 1 := by
    rw [@posetIntegral_def Bool Unit _ boolAntichainOrder, hcube, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun _ _ ↦ (1 : ℂ))]
    simp [hIoo1]
  refine ⟨boolAntichainOrder, hft, htf, htotal, ?_⟩
  let po₁ := @adjoinPartialOrder Bool boolAntichainOrder false true htf
  let po₂ := @adjoinPartialOrder Bool boolAntichainOrder true false hft
  have hint : IntegrableOn (fun _t : Bool → ℝ ↦ ∏ _b : Bool, (1 : ℂ))
      (@orderPolytope Bool boolAntichainOrder) := by
    rw [hcube]; unfold IntegrableOn; rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ ↦ integrableOn_const (by simp)
  have hsplit := @posetIntegral_eq_add_adjoinPartialOrder Bool Unit _ boolAntichainOrder
    false true hft htf (fun _ _ ↦ (1 : ℂ)) (fun _ ↦ ()) hint
  let e : @OrderIso Bool Bool po₁.toLE po₂.toLE :=
    { toFun := not, invFun := not, left_inv := Bool.not_not, right_inv := Bool.not_not
      map_rel_iff' := by
        intro a b
        change (not a = not b ∨ (not a = true ∧ false = not b)) ↔
          (a = b ∨ (a = false ∧ true = b))
        cases a <;> cases b <;> decide }
  have heq : @posetIntegral Bool Unit _ po₁ (fun _ _ ↦ 1) (fun _ ↦ ()) =
      @posetIntegral Bool Unit _ po₂ (fun _ _ ↦ 1) (fun _ ↦ ()) :=
    @posetIntegral_congr_orderIso Bool Bool Unit _ po₁ _ po₂ e (fun _ _ ↦ 1) (fun _ ↦ ())
  rw [htotal, heq] at hsplit
  have h2 : @posetIntegral Bool Unit _ po₂ (fun _ _ ↦ 1) (fun _ ↦ ()) = 1 / 2 := by
    linear_combination -hsplit / 2
  exact ⟨heq.trans h2, h2⟩

end CanonicalForms

end MultipleZeta
