module

public import PaperLib.Combinatorics.Hypergraph.TowsnerGraph

/-!
# $\mathrm{M}^{(k)}_d$-Norm, Polynomial Equivalence, and Towsner's Equivalence Theorem

This module develops the generalized inner product `towsnerInner` and norm `towsnerNorm`
associated to Towsner's complete `d`-linear `k`-graph `towsnerGraph k d` ($\mathrm{M}^{(k)}_d$),
proves the generalized Cauchy–Schwarz inequality over $\mathrm{M}^{(k)}_d$, the
cut-to-$\mathrm{M}^{(k)}_d$ norm domination `‖f‖_{□^k_d} ≤ ‖f‖_{M^{(k)}_d}`, and the
quantitative $\mathrm{M}^{(k)}_d$-deviation bound, defines `ArePolynomiallyEquivalent`, and
establishes Towsner's Quantitative Equivalence Theorem for order-`d` hypergraph quasirandomness
(`d < k`) along with joint non-vacuity witnesses.

## Main declarations

- `Hypergraph.towsnerTuple`, `Hypergraph.towsnerInner`, `Hypergraph.towsnerDiag`,
  `Hypergraph.towsnerNorm`, `Hypergraph.towsnerDiag_eq_weightedHomDensity`,
  `Hypergraph.towsnerDiag_nonneg`, `Hypergraph.abs_towsnerInner_le_prod_towsnerNorm`,
  `Hypergraph.cutNorm_le_towsnerNorm`,
  `Hypergraph.SymUniform.weightedHomDensity_towsnerGraph_sub_le`:
  generalized Cauchy–Schwarz over $\mathrm{M}^{(k)}_d$, cut-to-$\mathrm{M}^{(k)}_d$ norm domination,
  and the quantitative bound $t(\mathrm{M}^{(k)}_d, H - \delta) \le
  2^{2^{\binom{k}{d} + 1}} c^{2^{-\binom{k}{d}}}$.
- `Hypergraph.ArePolynomiallyEquivalent`, `Hypergraph.ArePairwisePolynomiallyEquivalent`,
  `Hypergraph.PolyImplies`, `Hypergraph.polyImplies_trans`,
  `Hypergraph.polyImplies_of_power_law`: general polynomial-equivalence calculus on sized finite
  combinatorial classes.
- `Hypergraph.SymUniform.ArePolynomiallyEquivalent`,
  `Hypergraph.SymUniform.ArePairwisePolynomiallyEquivalent`,
  `Hypergraph.SymUniform.towsnerProp`, `Hypergraph.SymUniform.towsner_equivalence`:
  Towsner's Quantitative Equivalence Theorem for order-`d` quasirandomness (`d < k`).
- `Hypergraph.towsnerGraph_three_two_witness`, `Hypergraph.exists_nontrivial_towsner_witness`:
  concrete `k = 3, d = 2` invariants and joint non-vacuity witnesses for
  `SymUniform.towsner_equivalence`.

## References

* Davi Castro-Silva, *Quasirandom additive sets and Cayley hypergraphs*, arXiv:2305.03012 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

/-! ### Section 1: $\mathrm{M}^{(k)}_d$ inner product, norm, Cauchy–Schwarz, and deviation bound -/

namespace Hypergraph
section TowsnerNorm
variable {k d : ℕ}

/-- The `σ`-indexed `k`-tuple `j ↦ x ⟨j, σ|_{...}⟩` associated to `x : towsnerVertex k d → V`. -/
def towsnerTuple {V : Type*} (x : TauCeti.UniformHypergraph.towsnerVertex k d → V)
    (σ : {B : Finset (Fin k) // B.card = d} → Bool) : Fin k → V :=
  fun j ↦ x ⟨j, fun B ↦ σ ⟨B.val, B.property.1⟩⟩

lemma towsnerTuple_def {V : Type*} (x : TauCeti.UniformHypergraph.towsnerVertex k d → V)
    (σ : {B : Finset (Fin k) // B.card = d} → Bool) :
    towsnerTuple x σ = fun j ↦ x ⟨j, fun B ↦ σ ⟨B.val, B.property.1⟩⟩ := by rfl

@[simp, grind =] theorem towsnerTuple_apply {V : Type*}
    (x : TauCeti.UniformHypergraph.towsnerVertex k d → V)
    (σ : {B : Finset (Fin k) // B.card = d} → Bool) (j : Fin k) :
    towsnerTuple x σ j = x ⟨j, fun B ↦ σ ⟨B.val, B.property.1⟩⟩ := by rfl

variable {V : Type*} [Fintype V]

/-- The $\mathrm{M}^{(k)}_d$ generalized inner product `𝔼 x, ∏ σ, f σ (towsnerTuple x σ)`. -/
noncomputable def towsnerInner (d : ℕ)
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ) : ℝ :=
  𝔼 x : TauCeti.UniformHypergraph.towsnerVertex k d → V,
    ∏ σ : {B : Finset (Fin k) // B.card = d} → Bool, f σ (towsnerTuple x σ)

lemma towsnerInner_def (d : ℕ)
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ) :
    towsnerInner d f = 𝔼 x : TauCeti.UniformHypergraph.towsnerVertex k d → V,
      ∏ σ : {B : Finset (Fin k) // B.card = d} → Bool, f σ (towsnerTuple x σ) := by rfl

/-- Diagonal evaluation `towsnerInner d (fun _ ↦ f)` of the $\mathrm{M}^{(k)}_d$ inner product. -/
noncomputable def towsnerDiag (d : ℕ) (f : (Fin k → V) → ℝ) : ℝ := towsnerInner d (fun _ ↦ f)

lemma towsnerDiag_def (d : ℕ) (f : (Fin k → V) → ℝ) :
    towsnerDiag d f = towsnerInner d (fun _ ↦ f) := by rfl

/-- The $\mathrm{M}^{(k)}_d$-norm `‖f‖_{M^{(k)}_d} = towsnerDiag d f ^ (1 / 2 ^ (k.choose d))`. -/
noncomputable def towsnerNorm (d : ℕ) (f : (Fin k → V) → ℝ) : ℝ :=
  (towsnerDiag d f) ^ ((1 : ℝ) / ((2 ^ (k.choose d) : ℕ) : ℝ))

lemma towsnerNorm_def (d : ℕ) (f : (Fin k → V) → ℝ) :
    towsnerNorm d f = (towsnerDiag d f) ^ ((1 : ℝ) / ((2 ^ (k.choose d) : ℕ) : ℝ)) := by rfl

/-- For symmetric `w : (Fin k → V) → ℝ` and `d < k`, `towsnerDiag d w` equals
`weightedHomDensity (towsnerGraph k d) w`. -/
theorem towsnerDiag_eq_weightedHomDensity (hdk : d < k)
    {w : (Fin k → V) → ℝ} (hw : IsSymmetricTupleFun w) :
    towsnerDiag d w = weightedHomDensity (TauCeti.UniformHypergraph.towsnerGraph k d) w := by
  rw [towsnerDiag_def, towsnerInner_def, weightedHomDensity_eq_expect,
    TauCeti.UniformHypergraph.towsnerGraph_def]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_image fun _ _ _ _ h ↦ TauCeti.UniformHypergraph.towsnerEdge_injective hdk h]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  let αFun : Fin k → ↥(TauCeti.UniformHypergraph.towsnerEdge k d σ) := fun j ↦
    ⟨⟨j, fun B ↦ σ ⟨B.val, B.property.1⟩⟩, TauCeti.UniformHypergraph.mem_towsnerEdge_iff.mpr rfl⟩
  have hα_inj : Function.Injective αFun := fun _ _ h ↦
    congrArg (fun v : ↥(TauCeti.UniformHypergraph.towsnerEdge k d σ) ↦ v.val.1) h
  let α : Fin k ≃ ↥(TauCeti.UniformHypergraph.towsnerEdge k d σ) :=
    Equiv.ofBijective αFun ((Fintype.bijective_iff_injective_and_card αFun).mpr ⟨hα_inj, by
      rw [Fintype.card_fin, Fintype.card_coe, TauCeti.UniformHypergraph.card_towsnerEdge]⟩)
  exact (evalOnFinset_eq_of_equiv hw α x).symm

/-- For `H : SymUniform k V` and `d < k`, `towsnerDiag d H.indicator` equals
`H.homDensity (towsnerGraph k d)`. -/
theorem towsnerDiag_indicator_eq_homDensity (hdk : d < k) (H : SymUniform k V) :
    towsnerDiag d H.indicator = H.homDensity (TauCeti.UniformHypergraph.towsnerGraph k d) := by
  rw [SymUniform.homDensity_def]
  exact towsnerDiag_eq_weightedHomDensity hdk H.isSymmetricTupleFun_indicator

private def splitSigma {k d : ℕ} (I : {B : Finset (Fin k) // B.card = d}) :
    ({B : Finset (Fin k) // B.card = d} → Bool) ≃
      Bool × ({B : {B : Finset (Fin k) // B.card = d} // B ≠ I} → Bool) where
  toFun σ := (σ I, fun B ↦ σ B.val)
  invFun p B := if h : B = I then p.1 else p.2 ⟨B, h⟩
  left_inv σ := by funext B; by_cases h : B = I <;> simp [h]
  right_inv p := by
    rcases p with ⟨b, τ⟩
    refine Prod.ext (by simp) (funext fun B ↦ by simp [B.property])

private abbrev towsnerCommon (k d : ℕ) (I : {B : Finset (Fin k) // B.card = d}) : Type :=
  Σ j : {j : Fin k // j ∈ I.val}, ({B : Finset (Fin k) // B.card = d ∧ j.val ∉ B.val} → Bool)

private abbrev towsnerActive (k d : ℕ) (I : {B : Finset (Fin k) // B.card = d}) : Type :=
  Σ j : {j : Fin k // j ∉ I.val},
    ({B : Finset (Fin k) // B.card = d ∧ j.val ∉ B.val ∧ B ≠ I.val} → Bool)

private noncomputable instance instDecidableEqCommon (k d : ℕ)
    (I : {B : Finset (Fin k) // B.card = d}) : DecidableEq (towsnerCommon k d I) :=
  Classical.decEq _

private noncomputable instance instDecidableEqActive (k d : ℕ)
    (I : {B : Finset (Fin k) // B.card = d}) : DecidableEq (towsnerActive k d I) :=
  Classical.decEq _

private noncomputable instance instFintypeCommon (k d : ℕ)
    (I : {B : Finset (Fin k) // B.card = d}) : Fintype (towsnerCommon k d I) :=
  Sigma.instFintype

private noncomputable instance instFintypeActive (k d : ℕ)
    (I : {B : Finset (Fin k) // B.card = d}) : Fintype (towsnerActive k d I) :=
  Sigma.instFintype

private def towsnerVertexSplit (k d : ℕ) (I : {B : Finset (Fin k) // B.card = d}) :
    TauCeti.UniformHypergraph.towsnerVertex k d ≃
      towsnerCommon k d I ⊕ (Bool × towsnerActive k d I) where
  toFun v :=
    if hj : v.1 ∈ I.val then Sum.inl ⟨⟨v.1, hj⟩, v.2⟩
    else Sum.inr (v.2 ⟨I.val, I.property, hj⟩,
      ⟨⟨v.1, hj⟩, fun B ↦ v.2 ⟨B.val, B.property.1, B.property.2.1⟩⟩)
  invFun s := match s with
    | Sum.inl ⟨j, τ⟩ => ⟨j.val, τ⟩
    | Sum.inr (b, ⟨j, τ⟩) =>
        ⟨j.val, fun B ↦ if hB : B.val = I.val then b
          else τ ⟨B.val, B.property.1, B.property.2, hB⟩⟩
  left_inv v := by
    rcases v with ⟨j, τ⟩; dsimp only; by_cases hj : j ∈ I.val
    · simp only [hj, ↓reduceDIte]
    · simp only [hj, ↓reduceDIte]
      refine Sigma.ext rfl (heq_of_eq (funext fun B ↦ ?_))
      by_cases hB : B.val = I.val
      · simp only [hB, ↓reduceDIte]; congr 1; exact Subtype.ext hB.symm
      · simp only [hB, ↓reduceDIte]
  right_inv s := by
    rcases s with ⟨⟨j, hj⟩, τ⟩ | ⟨b, ⟨⟨j, hj⟩, τ⟩⟩
    · simp only [hj, ↓reduceDIte]
    · simp only [hj, ↓reduceDIte]
      refine congrArg Sum.inr (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun B ↦ ?_))))
      simp only [B.property.2.2, ↓reduceDIte]

private lemma towsnerVertexSplit_inl {k d : ℕ} (I : {B : Finset (Fin k) // B.card = d})
    {v : TauCeti.UniformHypergraph.towsnerVertex k d} (hj : v.1 ∈ I.val) :
    towsnerVertexSplit k d I v = Sum.inl ⟨⟨v.1, hj⟩, v.2⟩ := by
  simp only [towsnerVertexSplit, Equiv.coe_fn_mk, hj, ↓reduceDIte]

private lemma towsnerVertexSplit_inr {k d : ℕ} (I : {B : Finset (Fin k) // B.card = d})
    {v : TauCeti.UniformHypergraph.towsnerVertex k d} (hj : v.1 ∉ I.val) :
    towsnerVertexSplit k d I v =
      Sum.inr (v.2 ⟨I.val, I.property, hj⟩,
        ⟨⟨v.1, hj⟩, fun B ↦ v.2 ⟨B.val, B.property.1, B.property.2.1⟩⟩) := by
  simp only [towsnerVertexSplit, Equiv.coe_fn_mk, hj, ↓reduceDIte]

private noncomputable def towsnerFiber (I : {B : Finset (Fin k) // B.card = d}) (b : Bool)
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ)
    (y : towsnerCommon k d I → V) : ℝ :=
  𝔼 z : towsnerActive k d I → V,
    ∏ τ : {B : {B : Finset (Fin k) // B.card = d} // B ≠ I} → Bool,
      f ((splitSigma I).symm (b, τ))
        (towsnerTuple (fun v ↦ match towsnerVertexSplit k d I v with
          | Sum.inl u => y u | Sum.inr (_, w) => z w) ((splitSigma I).symm (b, τ)))

private lemma towsnerInner_eq_expect_fiber_mul (I : {B : Finset (Fin k) // B.card = d})
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ) :
    towsnerInner d f =
      𝔼 y : towsnerCommon k d I → V, towsnerFiber I false f y * towsnerFiber I true f y := by
  let sp := splitSigma I; let vs := towsnerVertexSplit k d I
  let eval3 : (towsnerCommon k d I → V) → (towsnerActive k d I → V) →
      (towsnerActive k d I → V) → (towsnerCommon k d I ⊕ Bool × towsnerActive k d I) → V :=
    fun y z₀ z₁ s ↦ match s with
      | Sum.inl u => y u | Sum.inr (false, w) => z₀ w | Sum.inr (true, w) => z₁ w
  let eval2 : (towsnerCommon k d I → V) → (towsnerActive k d I → V) →
      (towsnerCommon k d I ⊕ Bool × towsnerActive k d I) → V :=
    fun y z s ↦ match s with | Sum.inl u => y u | Sum.inr (_, w) => z w
  let eX : ((towsnerCommon k d I → V) × ((towsnerActive k d I → V) ×
      (towsnerActive k d I → V))) ≃ (TauCeti.UniformHypergraph.towsnerVertex k d → V) :=
    { toFun := fun ⟨y, z₀, z₁⟩ v ↦ eval3 y z₀ z₁ (vs v)
      invFun := fun x ↦
        (fun u ↦ x (vs.symm (Sum.inl u)), fun w ↦ x (vs.symm (Sum.inr (false, w))),
         fun w ↦ x (vs.symm (Sum.inr (true, w))))
      left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp [vs, eval3]
      right_inv := fun x ↦ funext fun v ↦ by
        rcases hvs : vs v with u | ⟨_ | _, w⟩
        · have hv : v = vs.symm (Sum.inl u) := vs.eq_symm_apply.mpr hvs; rw [hv]; simp [vs, eval3]
        · have hv : v = vs.symm (Sum.inr (false, w)) := vs.eq_symm_apply.mpr hvs
          rw [hv]; simp [vs, eval3]
        · have hv : v = vs.symm (Sum.inr (true, w)) := vs.eq_symm_apply.mpr hvs
          rw [hv]; simp [vs, eval3] }
  have hprod (y : towsnerCommon k d I → V)
      (zz : (towsnerActive k d I → V) × (towsnerActive k d I → V)) :
      (∏ σ, f σ (towsnerTuple (eX (y, zz)) σ)) =
        (∏ τ, f (sp.symm (false, τ)) (towsnerTuple (fun v ↦ eval2 y zz.1 (vs v))
          (sp.symm (false, τ)))) *
        (∏ τ, f (sp.symm (true, τ)) (towsnerTuple (fun v ↦ eval2 y zz.2 (vs v))
          (sp.symm (true, τ)))) := by
    rw [← sp.symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    congr 1 <;> refine Finset.prod_congr rfl fun τ _ ↦ congrArg (f _) (funext fun j ↦ ?_)
    · simp only [towsnerTuple_apply]
      change eval3 y zz.1 zz.2 (vs _) = eval2 y zz.1 (vs _)
      by_cases hj : j ∈ I.val
      · have hvs : vs ⟨j, fun B ↦ sp.symm (false, τ) ⟨B.val, B.property.1⟩⟩ = _ :=
          towsnerVertexSplit_inl I hj
        rw [hvs]
      · have hval : sp.symm (false, τ) ⟨I.val, I.property⟩ = false := by
          change sp.symm (false, τ) I = false; simp [sp, splitSigma]
        have hvs : vs ⟨j, fun B ↦ sp.symm (false, τ) ⟨B.val, B.property.1⟩⟩ = _ :=
          towsnerVertexSplit_inr I hj
        rw [hvs]; dsimp only; rw [hval]
    · simp only [towsnerTuple_apply]
      change eval3 y zz.1 zz.2 (vs _) = eval2 y zz.2 (vs _)
      by_cases hj : j ∈ I.val
      · have hvs : vs ⟨j, fun B ↦ sp.symm (true, τ) ⟨B.val, B.property.1⟩⟩ = _ :=
          towsnerVertexSplit_inl I hj
        rw [hvs]
      · have hval : sp.symm (true, τ) ⟨I.val, I.property⟩ = true := by
          change sp.symm (true, τ) I = true; simp [sp, splitSigma]
        have hvs : vs ⟨j, fun B ↦ sp.symm (true, τ) ⟨B.val, B.property.1⟩⟩ = _ :=
          towsnerVertexSplit_inr I hj
        rw [hvs]; dsimp only; rw [hval]
  rw [towsnerInner_def, ← Fintype.expect_equiv eX _ _ fun _ ↦ rfl]
  simp_rw [← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  have hcongr (z₀ : towsnerActive k d I → V) :
      (𝔼 z₁, ∏ σ, f σ (towsnerTuple (eX (y, z₀, z₁)) σ)) =
        𝔼 z₁, (∏ τ, f (sp.symm (false, τ)) (towsnerTuple (fun v ↦ eval2 y z₀ (vs v))
          (sp.symm (false, τ)))) *
        (∏ τ, f (sp.symm (true, τ)) (towsnerTuple (fun v ↦ eval2 y z₁ (vs v))
          (sp.symm (true, τ)))) :=
    Finset.expect_congr rfl fun z₁ _ ↦ hprod y (z₀, z₁)
  rw [Finset.expect_congr rfl fun z₀ _ ↦ hcongr z₀, ← Fintype.expect_mul_expect]
  rfl

private lemma towsnerFiber_update (I : {B : Finset (Fin k) // B.card = d}) (b b' : Bool)
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ)
    (y : towsnerCommon k d I → V) :
    towsnerFiber I b' (fun σ ↦ f (Function.update σ I b)) y = towsnerFiber I b f y := by
  rw [towsnerFiber, towsnerFiber]
  refine Finset.expect_congr rfl fun z _ ↦ Finset.prod_congr rfl fun τ _ ↦ ?_
  have hupd : Function.update ((splitSigma I).symm (b', τ)) I b =
      (splitSigma I).symm (b, τ) := funext fun B ↦ by by_cases h : B = I <;> simp [splitSigma, h]
  rw [hupd]; congr 1; funext j
  let eval2 : (towsnerCommon k d I ⊕ Bool × towsnerActive k d I) → V :=
    fun s ↦ match s with | Sum.inl u => y u | Sum.inr (_, w) => z w
  change eval2 (towsnerVertexSplit k d I _) = eval2 (towsnerVertexSplit k d I _)
  by_cases hj : j ∈ I.val
  · rw [towsnerVertexSplit_inl I hj, towsnerVertexSplit_inl I hj]
    dsimp only [eval2]; congr 1; refine Sigma.ext rfl (heq_of_eq (funext fun B ↦ ?_))
    have hne : (⟨B.val, B.property.1⟩ : {B : Finset (Fin k) // B.card = d}) ≠ I := fun heq ↦
      B.property.2 (by change j ∈ B.val; rwa [congrArg Subtype.val heq])
    simp [splitSigma, hne]
  · rw [towsnerVertexSplit_inr I hj, towsnerVertexSplit_inr I hj]
    dsimp only [eval2]; congr 1; refine Sigma.ext rfl (heq_of_eq (funext fun B ↦ ?_))
    have hne : (⟨B.val, B.property.1⟩ : {B : Finset (Fin k) // B.card = d}) ≠ I := fun heq ↦
      B.property.2.2 (congrArg Subtype.val heq)
    simp [splitSigma, hne]

private lemma towsnerInner_update_nonneg (I : {B : Finset (Fin k) // B.card = d}) (b : Bool)
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ) :
    0 ≤ towsnerInner d (fun σ ↦ f (Function.update σ I b)) := by
  rw [towsnerInner_eq_expect_fiber_mul I]; refine Finset.expect_nonneg fun y _ ↦ ?_
  rw [towsnerFiber_update, towsnerFiber_update]; exact mul_self_nonneg _

private lemma towsnerInner_sq_le_mul_update (I : {B : Finset (Fin k) // B.card = d})
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ) :
    (towsnerInner d f) ^ 2 ≤ towsnerInner d (fun σ ↦ f (Function.update σ I false)) *
      towsnerInner d (fun σ ↦ f (Function.update σ I true)) := by
  rw [towsnerInner_eq_expect_fiber_mul I f,
    towsnerInner_eq_expect_fiber_mul I (fun σ ↦ f (Function.update σ I false)),
    towsnerInner_eq_expect_fiber_mul I (fun σ ↦ f (Function.update σ I true))]
  simp_rw [towsnerFiber_update, ← sq]; exact Finset.expect_mul_sq_le_sq_mul_sq Finset.univ _ _

/-- For `d ≤ k`, `towsnerDiag d f` is nonnegative. -/
theorem towsnerDiag_nonneg (hdk : d ≤ k) (f : (Fin k → V) → ℝ) : 0 ≤ towsnerDiag d f := by
  obtain ⟨t, _, _, hcard⟩ := Finset.exists_subsuperset_card_eq
    (s := (∅ : Finset (Fin k))) (t := Finset.univ) (n := d) (Finset.empty_subset _)
    (Nat.zero_le d) (by rw [Finset.card_univ, Fintype.card_fin]; exact hdk)
  rw [towsnerDiag_def]; exact towsnerInner_update_nonneg ⟨t, hcard⟩ false (fun _ ↦ f)

/-- `towsnerNorm d f` is nonnegative when `d ≤ k`. -/
theorem towsnerNorm_nonneg (hdk : d ≤ k) (f : (Fin k → V) → ℝ) : 0 ≤ towsnerNorm d f :=
  Real.rpow_nonneg (towsnerDiag_nonneg hdk f) _

/-- Raising `towsnerNorm d f` to `2 ^ (k.choose d)` recovers `towsnerDiag d f` when `d ≤ k`. -/
@[simp] theorem towsnerNorm_pow (hdk : d ≤ k) (f : (Fin k → V) → ℝ) :
    (towsnerNorm d f) ^ (2 ^ (k.choose d)) = towsnerDiag d f := by
  rw [towsnerNorm_def, one_div]
  exact Real.rpow_inv_natCast_pow (towsnerDiag_nonneg hdk f) (pow_ne_zero _ two_ne_zero)

private lemma card_powersetCard_eq (k d : ℕ) :
    Fintype.card {B : Finset (Fin k) // B.card = d} = k.choose d := by
  let heqv : {B : Finset (Fin k) // B.card = d} ≃
      ↥((Finset.univ : Finset (Fin k)).powersetCard d) :=
    ⟨fun B ↦ ⟨B.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B.val, B.property⟩⟩,
     fun B ↦ ⟨B.val, (Finset.mem_powersetCard.mp B.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Polynomial-power generalized Cauchy–Schwarz inequality over $\mathrm{M}^{(k)}_d$. -/
theorem abs_towsnerInner_pow_le_prod_towsnerDiag (hdk : d ≤ k)
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ) :
    |towsnerInner d f| ^ (2 ^ (k.choose d)) ≤
      ∏ σ : {B : Finset (Fin k) // B.card = d} → Bool, towsnerDiag d (f σ) := by
  let α := {B : Finset (Fin k) // B.card = d}
  let eα : α ≃ Fin (k.choose d) := Fintype.equivFinOfCardEq (card_powersetCard_eq k d)
  let m := 2 ^ (k.choose d)
  suffices hind : ∀ (r : ℕ), r ≤ k.choose d → ∀ (g : (α → Bool) → (Fin k → V) → ℝ),
      (∀ σ₁ σ₂ : α → Bool, (∀ B : α, (eα B : ℕ) < r → σ₁ B = σ₂ B) → g σ₁ = g σ₂) →
      |towsnerInner d g| ^ m ≤ ∏ σ : α → Bool, towsnerDiag d (g σ) from
    hind (k.choose d) le_rfl f fun _ _ h ↦ congrArg f (funext fun B ↦ h B (eα B).isLt)
  intro r; induction r with
  | zero =>
      intro _ g hg
      have hconst (σ : α → Bool) : g σ = g (fun _ ↦ false) :=
        hg σ (fun _ ↦ false) fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim
      have hinner : towsnerInner d g = towsnerDiag d (g (fun _ ↦ false)) := by
        rw [towsnerInner_def, towsnerDiag_def, towsnerInner_def]
        exact Finset.expect_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun σ _ ↦ by rw [hconst σ]
      rw [hinner, abs_of_nonneg (towsnerDiag_nonneg hdk _),
        Finset.prod_congr rfl fun σ _ ↦ by rw [hconst σ], Finset.prod_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, card_powersetCard_eq]
  | succ r ih =>
      intro hr g hg; let I : α := eα.symm ⟨r, hr⟩
      have hdep (b : Bool) : ∀ σ₁ σ₂ : α → Bool, (∀ B : α, (eα B : ℕ) < r → σ₁ B = σ₂ B) →
          g (Function.update σ₁ I b) = g (Function.update σ₂ I b) := fun σ₁ σ₂ h ↦
        hg _ _ fun B hlt ↦ by
          by_cases hBI : B = I
          · subst hBI; simp
          · have hne : (eα B : ℕ) ≠ r :=
              fun heq ↦ hBI (eα.injective (Fin.ext (by simpa [I] using heq)))
            rw [Function.update_of_ne hBI, Function.update_of_ne hBI]; exact h B (by omega)
      let g_b : Bool → (α → Bool) → (Fin k → V) → ℝ := fun b σ ↦ g (Function.update σ I b)
      have ih₀ := ih (Nat.le_of_succ_le hr) (g_b false) (hdep false)
      have ih₁ := ih (Nat.le_of_succ_le hr) (g_b true) (hdep true)
      have hcs : |towsnerInner d g| ^ 2 ≤
          |towsnerInner d (g_b false)| * |towsnerInner d (g_b true)| := by
        rw [sq_abs]
        exact (towsnerInner_sq_le_mul_update I g).trans ((le_abs_self _).trans_eq (abs_mul _ _))
      let U : Bool → Finset (α → Bool) := fun b ↦ Finset.univ.filter fun σ ↦ σ I = b
      have hpart (F : (α → Bool) → ℝ) :
          (∏ σ : α → Bool, F σ) = (∏ σ ∈ U false, F σ) * (∏ σ ∈ U true, F σ) := by
        rw [← Finset.prod_union]
        · congr 1; ext σ; simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]; cases σ I <;> simp
        · rw [Finset.disjoint_filter]; intro σ _ h₀ h₁; rw [h₀] at h₁; exact Bool.noConfusion h₁
      let flipI : (α → Bool) ≃ (α → Bool) :=
        ⟨fun σ ↦ Function.update σ I (!σ I), fun σ ↦ Function.update σ I (!σ I),
         fun σ ↦ by funext B; by_cases hB : B = I <;> simp [hB],
         fun σ ↦ by funext B; by_cases hB : B = I <;> simp [hB]⟩
      have hprod_b (b : Bool) :
          (∏ σ : α → Bool, towsnerDiag d (g_b b σ)) = (∏ σ ∈ U b, towsnerDiag d (g σ)) ^ 2 := by
        have hself : (∏ σ ∈ U b, towsnerDiag d (g_b b σ)) = ∏ σ ∈ U b, towsnerDiag d (g σ) :=
          Finset.prod_congr rfl fun σ hσ ↦ by
            have hσI : σ I = b := (Finset.mem_filter.mp hσ).2
            have hupd : Function.update σ I b = σ := by
              funext B; by_cases hB : B = I <;> [subst hB; skip] <;> simp [*]
            exact congrArg (towsnerDiag d) (congrArg g hupd)
        have hflip : (∏ σ ∈ U (!b), towsnerDiag d (g_b b σ)) = ∏ σ ∈ U b, towsnerDiag d (g σ) := by
          refine Finset.prod_equiv flipI (fun σ ↦ ?_) (fun σ hσ ↦ ?_)
          · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, flipI, Equiv.coe_fn_mk,
              Function.update_self]; cases σ I <;> cases b <;> simp
          · have hσI : σ I = !b := (Finset.mem_filter.mp hσ).2
            have hupd : Function.update σ I b = flipI σ := by
              funext B; by_cases hB : B = I
              · subst hB; simp [flipI, hσI]
              · simp [flipI, hB]
            exact congrArg (towsnerDiag d) (congrArg g hupd)
        cases b
        · change (∏ σ ∈ U true, towsnerDiag d (g_b false σ)) = _ at hflip
          rw [hpart, hself, hflip, sq]
        · change (∏ σ ∈ U false, towsnerDiag d (g_b true σ)) = _ at hflip
          rw [hpart, hself, hflip, sq]
      have hsq_le : (|towsnerInner d g| ^ m) ^ 2 ≤ (∏ σ : α → Bool, towsnerDiag d (g σ)) ^ 2 := by
        calc (|towsnerInner d g| ^ m) ^ 2 = (|towsnerInner d g| ^ 2) ^ m := by ring
          _ ≤ (|towsnerInner d (g_b false)| * |towsnerInner d (g_b true)|) ^ m :=
              pow_le_pow_left₀ (sq_nonneg _) hcs _
          _ = (|towsnerInner d (g_b false)| ^ m) * (|towsnerInner d (g_b true)| ^ m) :=
              mul_pow _ _ _
          _ ≤ (∏ σ, towsnerDiag d (g_b false σ)) * (∏ σ, towsnerDiag d (g_b true σ)) :=
              mul_le_mul ih₀ ih₁ (by positivity)
                (Finset.prod_nonneg fun _ _ ↦ towsnerDiag_nonneg hdk _)
          _ = (∏ σ ∈ U false, towsnerDiag d (g σ)) ^ 2 *
                (∏ σ ∈ U true, towsnerDiag d (g σ)) ^ 2 := by rw [hprod_b false, hprod_b true]
          _ = (∏ σ : α → Bool, towsnerDiag d (g σ)) ^ 2 := by rw [hpart, mul_pow]
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (Finset.prod_nonneg fun _ _ ↦ towsnerDiag_nonneg hdk _) hsq_le

/-- **Generalized Cauchy–Schwarz inequality** over $\mathrm{M}^{(k)}_d$. -/
theorem abs_towsnerInner_le_prod_towsnerNorm (hdk : d ≤ k)
    (f : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ) :
    |towsnerInner d f| ≤ ∏ σ : {B : Finset (Fin k) // B.card = d} → Bool, towsnerNorm d (f σ) := by
  have hpow : |towsnerInner d f| ^ (2 ^ (k.choose d)) ≤
      (∏ σ : {B : Finset (Fin k) // B.card = d} → Bool, towsnerNorm d (f σ)) ^
        (2 ^ (k.choose d)) := by
    rw [← Finset.prod_pow]; simp_rw [towsnerNorm_pow hdk]
    exact abs_towsnerInner_pow_le_prod_towsnerDiag hdk f
  exact le_of_pow_le_pow_left₀ (pow_ne_zero _ two_ne_zero)
    (Finset.prod_nonneg fun σ _ ↦ towsnerNorm_nonneg hdk (f σ)) hpow

/-- Pointwise `L^∞` bound on `towsnerNorm d f`. -/
theorem towsnerNorm_le_of_abs_le (hdk : d ≤ k) [Nonempty V] {f : (Fin k → V) → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) : towsnerNorm d f ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (f (Classical.arbitrary _))).trans (hf _)
  have hdiag : towsnerDiag d f ≤ M ^ (2 ^ (k.choose d)) := by
    rw [towsnerDiag_def, towsnerInner_def]
    refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ hf _).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        card_powersetCard_eq])
  rw [← towsnerNorm_pow hdk] at hdiag
  exact le_of_pow_le_pow_left₀ (pow_ne_zero _ two_ne_zero) hM hdiag

private lemma expect_prod_subset_towsner_le [Nonempty V] (hdk : d ≤ k)
    (T : Finset ({B : Finset (Fin k) // B.card = d} → Bool)) (H : SymUniform k V) :
    (𝔼 x : TauCeti.UniformHypergraph.towsnerVertex k d → V,
        ∏ σ ∈ T, H.indicator (towsnerTuple x σ)) ≤ (towsnerNorm d H.indicator) ^ #T := by
  classical
  let g : ({B : Finset (Fin k) // B.card = d} → Bool) → (Fin k → V) → ℝ :=
    fun σ y ↦ if σ ∈ T then H.indicator y else 1
  have hinner : (𝔼 x : TauCeti.UniformHypergraph.towsnerVertex k d → V,
      ∏ σ ∈ T, H.indicator (towsnerTuple x σ)) = towsnerInner d g := by
    rw [towsnerInner_def]; refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [← Finset.prod_sdiff (Finset.subset_univ T)]
    have h1 : (∏ σ ∈ Finset.univ \ T, g σ (towsnerTuple x σ)) = 1 :=
      Finset.prod_eq_one fun σ hσ ↦ by simp [g, (Finset.mem_sdiff.mp hσ).2]
    have h2 : (∏ σ ∈ T, g σ (towsnerTuple x σ)) = ∏ σ ∈ T, H.indicator (towsnerTuple x σ) :=
      Finset.prod_congr rfl fun σ hσ ↦ by simp [g, hσ]
    rw [h1, h2, one_mul]
  have hcs := (le_abs_self _).trans (abs_towsnerInner_le_prod_towsnerNorm hdk g)
  rw [← hinner] at hcs; refine hcs.trans ?_
  rw [← Finset.prod_sdiff (Finset.subset_univ T)]
  have hprod1 : (∏ σ ∈ Finset.univ \ T, towsnerNorm d (g σ)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ ↦ towsnerNorm_nonneg hdk _) fun σ hσ ↦ ?_
    have hg1 : g σ = fun _ ↦ 1 := funext fun _ ↦ by simp [g, (Finset.mem_sdiff.mp hσ).2]
    rw [hg1]; exact towsnerNorm_le_of_abs_le hdk fun _ ↦ by norm_num
  have hprod2 : (∏ σ ∈ T, towsnerNorm d (g σ)) = (towsnerNorm d H.indicator) ^ #T := by
    have hcongr : (∏ σ ∈ T, towsnerNorm d (g σ)) = ∏ _ ∈ T, towsnerNorm d H.indicator :=
      Finset.prod_congr rfl fun σ hσ ↦ by
        have hg : g σ = H.indicator := funext fun _ ↦ by simp [g, hσ]
        rw [hg]
    rw [hcongr, Finset.prod_const]
  rw [hprod2]; exact mul_le_of_le_one_left (pow_nonneg (towsnerNorm_nonneg hdk _) _) hprod1

/-- **Cut-to-$\mathrm{M}^{(k)}_d$ norm bound**: `cutNorm d f ≤ towsnerNorm d f` whenever `d < k`. -/
theorem cutNorm_le_towsnerNorm (hdk : d < k) (f : (Fin k → V) → ℝ) :
    cutNorm d f ≤ towsnerNorm d f := by
  classical
  by_cases hV : Nonempty V
  · rw [cutNorm_le_iff]; intro S
    let α := {B : Finset (Fin k) // B.card = d}
    let σ₀ : α → Bool := fun _ ↦ false
    let σOf : α → α → Bool := fun D B ↦ decide (B = D)
    have hσOf_inj : Function.Injective σOf := fun D₁ D₂ heq ↦ by
      have h : decide (D₁ = D₁) = decide (D₁ = D₂) := congrFun heq D₁
      exact of_decide_eq_true (h.symm.trans (decide_eq_true rfl))
    have hσOf_ne (D : α) : σOf D ≠ σ₀ := fun heq ↦ by
      have h := congrFun heq D; simp [σOf, σ₀] at h
    let g : (α → Bool) → (Fin k → V) → ℝ := fun σ y ↦
      if σ = σ₀ then f y
      else if hD : ∃ D : α, σ = σOf D then
        if (fun j : ↥hD.choose.val ↦ y j.val) ∈ S hD.choose then 1 else 0
      else 1
    have hprod (x : TauCeti.UniformHypergraph.towsnerVertex k d → V) :
        (∏ σ : α → Bool, g σ (towsnerTuple x σ)) =
          f (towsnerTuple x σ₀) *
            ∏ D : α,
              if (fun j : ↥D.val ↦ towsnerTuple x σ₀ j.val) ∈ S D then (1 : ℝ) else 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀)]
      have hhead : g σ₀ (towsnerTuple x σ₀) = f (towsnerTuple x σ₀) := by simp [g]
      rw [hhead]; congr 1
      let W : Finset (α → Bool) := Finset.univ.image σOf
      have hW_sub : W ⊆ Finset.univ.erase σ₀ := by
        intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨D, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hσOf_ne D, Finset.mem_univ _⟩
      rw [← Finset.prod_sdiff hW_sub]
      have hrest : (∏ σ ∈ (Finset.univ.erase σ₀) \ W, g σ (towsnerTuple x σ)) = 1 := by
        refine Finset.prod_eq_one fun σ hσ ↦ ?_
        have hs := Finset.mem_sdiff.mp hσ; have hne : σ ≠ σ₀ := Finset.ne_of_mem_erase hs.1
        have hnotD : ¬ ∃ D : α, σ = σOf D := fun ⟨D, hD⟩ ↦
          hs.2 (Finset.mem_image.mpr ⟨D, Finset.mem_univ D, hD.symm⟩)
        simp [g, hne, hnotD]
      rw [hrest, one_mul, Finset.prod_image fun D₁ _ D₂ _ h ↦ hσOf_inj h]
      refine Finset.prod_congr rfl fun D _ ↦ ?_
      have hex : ∃ D' : α, σOf D = σOf D' := ⟨D, rfl⟩
      have hD_eq : hex.choose = D := hσOf_inj hex.choose_spec.symm
      have hrestr : (fun j : ↥D.val ↦ towsnerTuple x (σOf D) j.val) =
          fun j : ↥D.val ↦ towsnerTuple x σ₀ j.val := by
        funext j; simp only [towsnerTuple_apply]
        congr 1; refine Sigma.ext rfl (heq_of_eq (funext fun B ↦ ?_))
        have hneB : B.val ≠ D.val := fun heq ↦ B.property.2 (by rw [heq]; exact j.property)
        have hneB' : (⟨B.val, B.property.1⟩ : α) ≠ D := fun heq ↦ hneB (congrArg Subtype.val heq)
        simp [σOf, σ₀, hneB']
      have hchoose :
          (if (fun j : ↥hex.choose.val ↦ towsnerTuple x (σOf D) j.val) ∈ S hex.choose
            then (1 : ℝ) else 0) =
          if (fun j : ↥D.val ↦ towsnerTuple x σ₀ j.val) ∈ S D then 1 else 0 := by
        have h1 : (if (fun j : ↥hex.choose.val ↦ towsnerTuple x (σOf D) j.val) ∈ S hex.choose
            then (1 : ℝ) else 0) =
            if (fun j : ↥D.val ↦ towsnerTuple x (σOf D) j.val) ∈ S D then 1 else 0 := by
          rw [hD_eq]
        rw [h1, hrestr]
      have hite1 : ¬ σOf D = σ₀ := hσOf_ne D
      dsimp only [g]
      simp only [hite1, ↓reduceIte, hex, ↓reduceDIte, hchoose]
    have hinner : towsnerInner d g =
        𝔼 y : Fin k → V,
          f y * ∏ D : α, if (fun j : ↥D.val ↦ y j.val) ∈ S D then (1 : ℝ) else 0 := by
      rw [towsnerInner_def, Finset.expect_congr rfl fun x _ ↦ hprod x]
      let W := {v : TauCeti.UniformHypergraph.towsnerVertex k d // v.2 ≠ fun _ ↦ false}
      let _ : Fintype W := Fintype.ofFinite W
      let vsEquiv : TauCeti.UniformHypergraph.towsnerVertex k d ≃ Fin k ⊕ W :=
        { toFun := fun v ↦ if h : v.2 = fun _ ↦ false then Sum.inl v.1 else Sum.inr ⟨v, h⟩
          invFun := fun s ↦ match s with
            | Sum.inl j => ⟨j, fun _ ↦ false⟩ | Sum.inr v => v.val
          left_inv := fun v ↦ by
            by_cases h : v.2 = fun _ ↦ false
            · simp only [h, ↓reduceDIte]; exact Sigma.ext rfl (heq_of_eq h.symm)
            · simp only [h, ↓reduceDIte]
          right_inv := fun s ↦ by
            rcases s with j | ⟨v, hv⟩
            · simp only [↓reduceDIte]
            · simp only [hv, ↓reduceDIte] }
      let evalS : (Fin k → V) → (W → V) → (Fin k ⊕ W) → V := fun y z s ↦
        match s with | Sum.inl j => y j | Sum.inr w => z w
      let eX : ((Fin k → V) × (W → V)) ≃
          (TauCeti.UniformHypergraph.towsnerVertex k d → V) :=
        { toFun := fun ⟨y, z⟩ v ↦ evalS y z (vsEquiv v)
          invFun := fun x ↦ (towsnerTuple x σ₀, fun w ↦ x w.val)
          left_inv := fun ⟨y, z⟩ ↦ Prod.ext
            (funext fun j ↦ by
              have hvs : vsEquiv ⟨j, fun _ ↦ false⟩ = Sum.inl j := by
                simp only [vsEquiv, Equiv.coe_fn_mk, ↓reduceDIte]
              change evalS y z (vsEquiv ⟨j, fun _ ↦ false⟩) = y j; rw [hvs])
            (funext fun w ↦ by
              have hvs : vsEquiv w.val = Sum.inr w := by
                simp only [vsEquiv, Equiv.coe_fn_mk, w.property, ↓reduceDIte]; rfl
              change evalS y z (vsEquiv w.val) = z w; rw [hvs])
          right_inv := fun x ↦ funext fun v ↦ by
            by_cases h : v.2 = fun _ ↦ false
            · have hvs : vsEquiv v = Sum.inl v.1 := by
                simp only [vsEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte]
              change evalS _ _ (vsEquiv v) = x v
              rw [hvs]; simp only [evalS, towsnerTuple_apply, σ₀]
              congr 1; exact Sigma.ext rfl (heq_of_eq h.symm)
            · have hvs : vsEquiv v = Sum.inr ⟨v, h⟩ := by
                simp only [vsEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte]
              change evalS _ _ (vsEquiv v) = x v; rw [hvs] }
      have hcongr (p : (Fin k → V) × (W → V)) :
          (f p.1 * ∏ D : α, if (fun j : ↥D.val ↦ p.1 j.val) ∈ S D then (1 : ℝ) else 0) =
            (f (towsnerTuple (eX p) σ₀) * ∏ D : α,
              if (fun j : ↥D.val ↦ towsnerTuple (eX p) σ₀ j.val) ∈ S D then (1 : ℝ) else 0) := by
        have hy : towsnerTuple (eX p) σ₀ = p.1 := by
          funext j
          have hvs : vsEquiv ⟨j, fun _ ↦ false⟩ = Sum.inl j := by
            simp only [vsEquiv, Equiv.coe_fn_mk, ↓reduceDIte]
          change evalS p.1 p.2 (vsEquiv ⟨j, fun _ ↦ false⟩) = p.1 j; rw [hvs]
        rw [hy]
      rw [← Fintype.expect_equiv eX _ _ hcongr, ← Finset.univ_product_univ, Finset.expect_product]
      exact Finset.expect_congr rfl fun y _ ↦
        Fintype.expect_const
          (f y * ∏ D : α, if (fun j : ↥D.val ↦ y j.val) ∈ S D then (1 : ℝ) else 0)
    have hprod_norm : (∏ σ : α → Bool, towsnerNorm d (g σ)) ≤ towsnerNorm d f := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀)]
      have hhead : towsnerNorm d (g σ₀) = towsnerNorm d f := by simp [g]
      rw [hhead]; refine mul_le_of_le_one_right (towsnerNorm_nonneg hdk.le f) ?_
      refine Finset.prod_le_one₀ (fun σ _ ↦ towsnerNorm_nonneg hdk.le (g σ)) fun σ hσ ↦ ?_
      have hne : σ ≠ σ₀ := Finset.ne_of_mem_erase hσ
      refine towsnerNorm_le_of_abs_le hdk.le fun y ↦ ?_
      simp only [g, hne, ↓reduceIte]; split_ifs <;> norm_num
    rw [← hinner]; exact (abs_towsnerInner_le_prod_towsnerNorm hdk.le g).trans hprod_norm
  · have hemp : IsEmpty (Fin k → V) := by
      rw [not_nonempty_iff] at hV; exact ⟨fun x ↦ hV.false (x ⟨0, by omega⟩)⟩
    have hcut0 : cutNorm d f = 0 :=
      le_antisymm ((cutNorm_le_iff _ _).mpr fun _ ↦ by simp [Finset.expect]) (cutNorm_nonneg _ _)
    have htn0 : towsnerNorm d f = 0 := by
      have hempX : IsEmpty (TauCeti.UniformHypergraph.towsnerVertex k d → V) := by
        rw [not_nonempty_iff] at hV
        exact ⟨fun x ↦ hV.false (x ⟨⟨0, by omega⟩, fun _ ↦ false⟩)⟩
      rw [towsnerNorm_def, towsnerDiag_def, towsnerInner_def]
      have hexp0 : (𝔼 x : TauCeti.UniformHypergraph.towsnerVertex k d → V,
          ∏ σ : {B : Finset (Fin k) // B.card = d} → Bool, f (towsnerTuple x σ)) = 0 := by
        simp [Finset.expect]
      rw [hexp0, Real.zero_rpow (by positivity)]
    rw [hcut0, htn0]

/-- Expectation of `f` is bounded by `towsnerNorm d f` when `d < k`. -/
theorem abs_expect_le_towsnerNorm (hdk : d < k) (f : (Fin k → V) → ℝ) :
    |𝔼 x : Fin k → V, f x| ≤ towsnerNorm d f := by
  classical
  refine le_trans ?_ (cutNorm_le_towsnerNorm hdk f)
  let S : ∀ B : {B : Finset (Fin k) // B.card = d}, Set (↥B.val → V) := fun _ ↦ Set.univ
  have heq : (𝔼 x : Fin k → V, f x) = 𝔼 x : Fin k → V, f x *
      ∏ B : {B : Finset (Fin k) // B.card = d},
        if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0 := by
    refine Finset.expect_congr rfl fun x _ ↦ ?_; simp [S]
  rw [heq]; convert le_cutNorm d f S

end TowsnerNorm

namespace SymUniform

/-- Quantitative $\mathrm{M}^{(k)}_d$-deviation bound: for `d < k` and `H : SymUniform k V` on a
nonempty finite vertex type `V`, if `H.homDensity (towsnerGraph k d) ≤
H.edgeDensity ^ (2 ^ (k.choose d)) + c`, then the centered homomorphism density of
`towsnerGraph k d` is at most `2 ^ (2 ^ (k.choose d + 1)) * c ^ (1 / 2 ^ (k.choose d))`. -/
theorem weightedHomDensity_towsnerGraph_sub_le {k d : ℕ} (hdk : d < k) {V : Type*} [Fintype V]
    [Nonempty V] (H : SymUniform k V) {c : ℝ}
    (hH : H.homDensity (TauCeti.UniformHypergraph.towsnerGraph k d) ≤
      H.edgeDensity ^ (2 ^ (k.choose d)) + c) :
    weightedHomDensity (TauCeti.UniformHypergraph.towsnerGraph k d)
        (fun x ↦ H.indicator x - H.edgeDensity) ≤
      (2 : ℝ) ^ (2 ^ (k.choose d + 1)) * c ^ ((1 : ℝ) / ((2 ^ (k.choose d) : ℕ) : ℝ)) := by
  classical
  let m : ℕ := 2 ^ (k.choose d); let δ : ℝ := H.edgeDensity; let x : ℝ := towsnerNorm d H.indicator
  have hm_pos : 0 < m := pow_pos zero_lt_two _
  have hδ0 : 0 ≤ δ := H.edgeDensity_nonneg; have hδ1 : δ ≤ 1 := H.edgeDensity_le_one
  have hx_le1 : x ≤ 1 := towsnerNorm_le_of_abs_le hdk.le fun y ↦ by
    rw [abs_of_nonneg (H.indicator_nonneg y)]; exact H.indicator_le_one y
  have hδ_le_x : δ ≤ x := by
    have h1 := abs_expect_le_towsnerNorm hdk H.indicator
    rwa [← H.edgeDensity_eq_expect_indicator, abs_of_nonneg hδ0] at h1
  have hxm : x ^ m = H.homDensity (TauCeti.UniformHypergraph.towsnerGraph k d) := by
    rw [show x ^ m = (towsnerNorm d H.indicator) ^ (2 ^ (k.choose d)) from rfl,
      towsnerNorm_pow hdk.le, towsnerDiag_indicator_eq_homDensity hdk]
  have hpow_le : x ^ m ≤ δ ^ m + c := hxm ▸ hH
  let u : ℝ := x - δ
  have hu0 : 0 ≤ u := sub_nonneg.mpr hδ_le_x; have hu1 : u ≤ 1 := by linarith
  have hum : u ^ m ≤ c := by
    have hbin : δ ^ m + u ^ m ≤ (δ + u) ^ m := by
      rw [add_pow]
      have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i ↦ δ ^ i * u ^ (m - i) * (m.choose i : ℝ))
        (s := {0, m}) (t := Finset.range (m + 1)) (fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rw [Finset.mem_range]; rcases hi with rfl | rfl <;> omega)
        (fun i _ _ ↦ by positivity)
      rw [Finset.sum_pair (Nat.ne_of_lt hm_pos)] at hsum_sub
      simpa [add_comm] using hsum_sub
    have hdu : δ + u = x := by ring
    rw [hdu] at hbin; linarith
  have hu_le_rpow : u ≤ c ^ ((1 : ℝ) / ((m : ℕ) : ℝ)) := by
    have hinv0 : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by positivity
    have hr := Real.rpow_le_rpow (pow_nonneg hu0 m) hum hinv0
    rw [one_div, Real.pow_rpow_inv_natCast hu0 (Nat.ne_of_gt hm_pos)] at hr
    simpa [one_div] using hr
  have hdev_eq : weightedHomDensity (TauCeti.UniformHypergraph.towsnerGraph k d)
      (fun y ↦ H.indicator y - δ) = towsnerDiag d (fun y ↦ H.indicator y - δ) :=
    (towsnerDiag_eq_weightedHomDensity hdk H.isSymmetricTupleFun_indicator_sub_edgeDensity).symm
  have hadd_nonneg : 0 ≤ towsnerDiag d (fun y ↦ H.indicator y + δ) := towsnerDiag_nonneg hdk.le _
  have hsum_diag :
      towsnerDiag d (fun y ↦ H.indicator y + δ) + towsnerDiag d (fun y ↦ H.indicator y - δ) =
        ∑ S : Finset ({B : Finset (Fin k) // B.card = d} → Bool),
          (δ ^ (m - #S) + (-δ) ^ (m - #S)) *
            𝔼 z : TauCeti.UniformHypergraph.towsnerVertex k d → V,
              ∏ σ ∈ S, H.indicator (towsnerTuple z σ) := by
    rw [towsnerDiag_def, towsnerInner_def, towsnerDiag_def, towsnerInner_def,
      ← Finset.expect_add_distrib]
    have hterm (z : TauCeti.UniformHypergraph.towsnerVertex k d → V) :
        (∏ σ, (H.indicator (towsnerTuple z σ) + δ)) +
          (∏ σ, (H.indicator (towsnerTuple z σ) - δ)) =
          ∑ S : Finset ({B : Finset (Fin k) // B.card = d} → Bool),
            (δ ^ (m - #S) + (-δ) ^ (m - #S)) * ∏ σ ∈ S, H.indicator (towsnerTuple z σ) := by
      have hp1 := Fintype.prod_add (fun σ ↦ H.indicator (towsnerTuple z σ)) (fun _ ↦ δ)
      have hp2 := Fintype.prod_add (fun σ ↦ H.indicator (towsnerTuple z σ)) (fun _ ↦ -δ)
      simp_rw [← sub_eq_add_neg] at hp2
      rw [hp1, hp2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hcardc : #Sᶜ = m - #S := by
        rw [Finset.card_compl, Fintype.card_fun, Fintype.card_bool, card_powersetCard_eq]
      simp only [Finset.prod_const, hcardc]; ring
    simp_rw [hterm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ (Finset.mul_expect _ _ _).symm
  have hsum_bound :
      towsnerDiag d (fun y ↦ H.indicator y + δ) + towsnerDiag d (fun y ↦ H.indicator y - δ) ≤
        (x + δ) ^ m + (x - δ) ^ m := by
    rw [hsum_diag]
    have hle (S : Finset ({B : Finset (Fin k) // B.card = d} → Bool)) :
        (δ ^ (m - #S) + (-δ) ^ (m - #S)) *
            𝔼 z : TauCeti.UniformHypergraph.towsnerVertex k d → V,
              ∏ σ ∈ S, H.indicator (towsnerTuple z σ) ≤
          (δ ^ (m - #S) + (-δ) ^ (m - #S)) * x ^ #S := by
      have hcoeff : 0 ≤ δ ^ (m - #S) + (-δ) ^ (m - #S) := by
        rcases Nat.even_or_odd (m - #S) with hev | hod
        · rw [hev.neg_pow]; positivity
        · rw [hod.neg_pow, add_neg_cancel]
      exact mul_le_mul_of_nonneg_left (expect_prod_subset_towsner_le hdk.le S H) hcoeff
    refine (Finset.sum_le_sum fun S _ ↦ hle S).trans_eq ?_
    have hm_eq : m = Fintype.card ({B : Finset (Fin k) // B.card = d} → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, card_powersetCard_eq]
    have hrhs1 : (x + δ) ^ m = ∑ S : Finset ({B : Finset (Fin k) // B.card = d} → Bool),
        (∏ _ ∈ S, x) * ∏ _ ∈ Sᶜ, δ := by
      calc (x + δ) ^ m = ∏ _ : {B : Finset (Fin k) // B.card = d} → Bool, (x + δ) := by
            rw [Finset.prod_const, Finset.card_univ, ← hm_eq]
        _ = ∑ S, (∏ _ ∈ S, x) * ∏ _ ∈ Sᶜ, δ := Fintype.prod_add _ _
    have hrhs2 : (x - δ) ^ m = ∑ S : Finset ({B : Finset (Fin k) // B.card = d} → Bool),
        (∏ _ ∈ S, x) * ∏ _ ∈ Sᶜ, (-δ) := by
      calc (x - δ) ^ m = ∏ _ : {B : Finset (Fin k) // B.card = d} → Bool, (x + (-δ)) := by
            rw [Finset.prod_const, Finset.card_univ, ← hm_eq]; ring
        _ = ∑ S, (∏ _ ∈ S, x) * ∏ _ ∈ Sᶜ, (-δ) := Fintype.prod_add _ _
    rw [hrhs1, hrhs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hcardc : #Sᶜ = m - #S := by
      rw [Finset.card_compl, Fintype.card_fun, Fintype.card_bool, card_powersetCard_eq]
    simp only [Finset.prod_const, hcardc]; ring
  have hplus_ge : (2 * δ) ^ m ≤ towsnerDiag d (fun y ↦ H.indicator y + δ) := by
    have h1 := abs_expect_le_towsnerNorm hdk (fun y ↦ H.indicator y + δ)
    have hexp : (𝔼 y : Fin k → V, (H.indicator y + δ)) = 2 * δ := by
      rw [Finset.expect_add_distrib, ← H.edgeDensity_eq_expect_indicator, Fintype.expect_const]
      ring
    rw [hexp, abs_of_nonneg (by positivity)] at h1
    have hpow := pow_le_pow_left₀ (by positivity) h1 m
    rwa [show towsnerNorm d (fun y ↦ H.indicator y + δ) ^ m =
        towsnerDiag d (fun y ↦ H.indicator y + δ) from towsnerNorm_pow hdk.le _] at hpow
  have hdiff_pow : (x + δ) ^ m - (2 * δ) ^ m ≤ (m : ℝ) * 2 ^ (m - 1) * u := by
    have hsplit : (x + δ) ^ m - (2 * δ) ^ m =
        u * ∑ i ∈ Finset.range m, (x + δ) ^ i * (2 * δ) ^ (m - 1 - i) := by
      have h1 := (geom_sum₂_mul (x + δ) (2 * δ) m).symm
      rw [show x + δ - 2 * δ = u by ring] at h1; rw [h1, mul_comm]
    rw [hsplit, mul_comm u]; refine mul_le_mul_of_nonneg_right ?_ hu0
    have hterm (i : ℕ) (hi : i ∈ Finset.range m) :
        (x + δ) ^ i * (2 * δ) ^ (m - 1 - i) ≤ 2 ^ (m - 1) := by
      have hi' : i < m := Finset.mem_range.mp hi
      calc (x + δ) ^ i * (2 * δ) ^ (m - 1 - i)
          ≤ 2 ^ i * 2 ^ (m - 1 - i) :=
            mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) i)
              (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (by positivity)
        _ = 2 ^ (i + (m - 1 - i)) := (pow_add 2 i (m - 1 - i)).symm
        _ = 2 ^ (m - 1) := by congr 1; omega
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfinal_u :
      towsnerDiag d (fun y ↦ H.indicator y - δ) ≤ ((m : ℝ) * 2 ^ (m - 1) + 1) * u := by
    have hum_le : u ^ m ≤ u := by
      simpa using pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ m from hm_pos)
    linarith
  have hm_le_pow : (m : ℝ) * 2 ^ (m - 1) + 1 ≤ 2 ^ (2 * m) := by
    have hm_le_pow2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (m : ℝ) * 2 ^ (m - 1) + 1
        ≤ 2 ^ m * 2 ^ (m - 1) + 2 ^ (2 * m - 1) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hm_le_pow2 (by positivity)) ?_
          exact_mod_cast Nat.one_le_pow _ 2 zero_lt_two
      _ = 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) := by rw [← pow_add]; congr 2; omega
      _ = 2 ^ (2 * m) := by rw [← two_mul, ← pow_succ']; congr 1; omega
  have hpow2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 ^ (k.choose d + 1)) := by
    congr 1; simp only [m, pow_succ]; ring
  rw [hdev_eq]
  calc towsnerDiag d (fun y ↦ H.indicator y - δ)
      ≤ ((m : ℝ) * 2 ^ (m - 1) + 1) * u := hfinal_u
    _ ≤ (2 : ℝ) ^ (2 * m) * u := mul_le_mul_of_nonneg_right hm_le_pow hu0
    _ ≤ (2 : ℝ) ^ (2 * m) * c ^ ((1 : ℝ) / ((m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hu_le_rpow (by positivity)
    _ = (2 : ℝ) ^ (2 ^ (k.choose d + 1)) * c ^ ((1 : ℝ) / ((2 ^ (k.choose d) : ℕ) : ℝ)) := by
        rw [hpow2]

end SymUniform
end Hypergraph

/-! ### Section 2: Polynomial equivalence and Towsner's Equivalence Theorem -/

namespace Hypergraph
section PolynomialEquivalence

/-- General polynomial equivalence of two error-indexed properties `P₁` and `P₂` on a class `α`
sized by `sz : α → ℕ`. -/
def ArePolynomiallyEquivalent {α : Type*} (sz : α → ℕ) (P₁ P₂ : α → ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (x : α) (ε : ℝ), 0 < ε → ε ≤ 1 → K / ε ^ K ≤ (sz x : ℝ) →
    (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ x c → P₂ x ε) ∧
      (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₂ x c → P₁ x ε)

lemma arePolynomiallyEquivalent_def {α : Type*} (sz : α → ℕ) (P₁ P₂ : α → ℝ → Prop) :
    ArePolynomiallyEquivalent sz P₁ P₂ ↔
      ∃ K : ℝ, 0 < K ∧ ∀ (x : α) (ε : ℝ), 0 < ε → ε ≤ 1 → K / ε ^ K ≤ (sz x : ℝ) →
        (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ x c → P₂ x ε) ∧
          (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₂ x c → P₁ x ε) := by rfl

/-- Pairwise polynomial equivalence of a finite family `P : Fin m → α → ℝ → Prop`. -/
def ArePairwisePolynomiallyEquivalent {α : Type*} {m : ℕ} (sz : α → ℕ)
    (P : Fin m → α → ℝ → Prop) : Prop :=
  ∀ i j : Fin m, ArePolynomiallyEquivalent sz (P i) (P j)

lemma arePairwisePolynomiallyEquivalent_def {α : Type*} {m : ℕ} (sz : α → ℕ)
    (P : Fin m → α → ℝ → Prop) :
    ArePairwisePolynomiallyEquivalent sz P ↔
      ∀ i j : Fin m, ArePolynomiallyEquivalent sz (P i) (P j) := by rfl

/-- One-directional polynomial implication between `P₁` and `P₂`. -/
def PolyImplies {α : Type*} (sz : α → ℕ) (P₁ P₂ : α → ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (x : α) (ε : ℝ), 0 < ε → ε ≤ 1 → K / ε ^ K ≤ (sz x : ℝ) →
    ∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ x c → P₂ x ε

theorem arePolynomiallyEquivalent_iff_polyImplies {α : Type*} (sz : α → ℕ)
    (P₁ P₂ : α → ℝ → Prop) :
    ArePolynomiallyEquivalent sz P₁ P₂ ↔ PolyImplies sz P₁ P₂ ∧ PolyImplies sz P₂ P₁ := by
  refine ⟨fun ⟨K, hK, h⟩ ↦ ⟨⟨K, hK, fun x ε hε0 hε1 hsz c hc0 hc1 hle hp ↦
    (h x ε hε0 hε1 hsz).1 c hc0 hc1 hle hp⟩, ⟨K, hK, fun x ε hε0 hε1 hsz c hc0 hc1 hle hp ↦
    (h x ε hε0 hε1 hsz).2 c hc0 hc1 hle hp⟩⟩, ?_⟩
  rintro ⟨⟨K₁, hK₁, h₁₂⟩, ⟨K₂, hK₂, h₂₁⟩⟩
  let K := max K₁ K₂ + 1
  refine ⟨K, by positivity, fun x ε hε0 hε1 hsz ↦ ?_⟩
  have hK1 : K₁ ≤ K := le_trans (le_max_left _ _) (by linarith)
  have hK2 : K₂ ≤ K := le_trans (le_max_right _ _) (by linarith)
  have hrpow1 : ε ^ K ≤ ε ^ K₁ := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hK1
  have hrpow2 : ε ^ K ≤ ε ^ K₂ := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hK2
  have hsz1 : K₁ / ε ^ K₁ ≤ (sz x : ℝ) := by
    calc K₁ / ε ^ K₁ ≤ K / ε ^ K₁ := div_le_div_of_nonneg_right hK1 (by positivity)
      _ ≤ K / ε ^ K := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hε0 K) hrpow1
      _ ≤ (sz x : ℝ) := hsz
  have hsz2 : K₂ / ε ^ K₂ ≤ (sz x : ℝ) := by
    calc K₂ / ε ^ K₂ ≤ K / ε ^ K₂ := div_le_div_of_nonneg_right hK2 (by positivity)
      _ ≤ K / ε ^ K := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hε0 K) hrpow2
      _ ≤ (sz x : ℝ) := hsz
  exact ⟨fun c hc0 hc1 hcle hp ↦ h₁₂ x ε hε0 hε1 hsz1 c hc0 hc1
      (hcle.trans (div_le_div₀ (by positivity) hrpow1 hK₁ hK1)) hp,
    fun c hc0 hc1 hcle hp ↦ h₂₁ x ε hε0 hε1 hsz2 c hc0 hc1
      (hcle.trans (div_le_div₀ (by positivity) hrpow2 hK₂ hK2)) hp⟩

theorem polyImplies_refl {α : Type*} (sz : α → ℕ) (P : α → ℝ → Prop)
    (hmono : ∀ x c₁ c₂, 0 < c₁ → c₁ ≤ c₂ → c₂ ≤ 1 → P x c₁ → P x c₂) :
    PolyImplies sz P P := by
  refine ⟨1, zero_lt_one, fun x ε hε0 hε1 _ c hc0 _ hcle hp ↦ ?_⟩
  rw [Real.rpow_one, div_one] at hcle; exact hmono x c ε hc0 hcle hε1 hp

theorem polyImplies_trans {α : Type*} (sz : α → ℕ) {P₁ P₂ P₃ : α → ℝ → Prop}
    (h₁₂ : PolyImplies sz P₁ P₂) (h₂₃ : PolyImplies sz P₂ P₃) : PolyImplies sz P₁ P₃ := by
  rcases h₁₂ with ⟨K₁, hK₁, f₁₂⟩; rcases h₂₃ with ⟨K₂, hK₂, f₂₃⟩
  let A : ℝ := max K₁ 1; let B : ℝ := max K₂ 1
  let K : ℝ := max (A * (B + 1) ^ A) ((A * B ^ A) * B + A) + 1
  have hA : 1 ≤ A := le_max_right K₁ 1; have hB : 1 ≤ B := le_max_right K₂ 1
  have hK1_le_A : K₁ ≤ A := le_max_left K₁ 1; have hK2_le_B : K₂ ≤ B := le_max_left K₂ 1
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun x ε hε0 hε1 hsz c hc0 hc1 hcle hp₁ ↦ ?_⟩
  let η : ℝ := ε ^ B / B
  have hη0 : 0 < η := div_pos (Real.rpow_pos_of_pos hε0 B) (by positivity)
  have hη1 : η ≤ 1 := div_le_one_of_le₀
    ((Real.rpow_le_one hε0.le hε1 (by positivity)).trans hB) (by positivity)
  have hη_le : η ≤ ε ^ K₂ / K₂ :=
    div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hK2_le_B) hK₂ hK2_le_B
  have hAB_le_K : A * B ^ A ≤ K := by
    have h1 : A * B ^ A ≤ A * B ^ A * B := le_mul_of_one_le_right (by positivity) hB
    linarith [le_max_right (A * (B + 1) ^ A) ((A * B ^ A) * B + A)]
  have hBA_le_K : B * A ≤ K := by
    have h1 : B ≤ B ^ A := Real.self_le_rpow_of_one_le hB hA
    have h2 : B * A ≤ A * B ^ A := by
      rw [mul_comm B A]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans hAB_le_K
  have hK2_le_K : K₂ ≤ K := by nlinarith
  have hsz2 : K₂ / ε ^ K₂ ≤ (sz x : ℝ) := by
    have hrpow : ε ^ K ≤ ε ^ K₂ := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hK2_le_K
    calc K₂ / ε ^ K₂ ≤ K / ε ^ K₂ := div_le_div_of_nonneg_right hK2_le_K (by positivity)
      _ ≤ K / ε ^ K := div_le_div_of_nonneg_left hK.le (Real.rpow_pos_of_pos hε0 K) hrpow
      _ ≤ (sz x : ℝ) := hsz
  have hηA_eq : η ^ A = ε ^ (B * A) / B ^ A := by
    rw [Real.div_rpow (Real.rpow_nonneg hε0.le B) (by positivity), ← Real.rpow_mul hε0.le]
  have hpow_ge : η ^ A ≤ η ^ K₁ := Real.rpow_le_rpow_of_exponent_ge hη0 hη1 hK1_le_A
  have hrpow_BA : ε ^ K ≤ ε ^ (B * A) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hBA_le_K
  have hsz1 : K₁ / η ^ K₁ ≤ (sz x : ℝ) := by
    calc K₁ / η ^ K₁ ≤ A / η ^ K₁ := div_le_div_of_nonneg_right hK1_le_A (by positivity)
      _ ≤ A / η ^ A :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hη0 A) hpow_ge
      _ = (A * B ^ A) / ε ^ (B * A) := by rw [hηA_eq, div_div_eq_mul_div]
      _ ≤ K / ε ^ (B * A) := div_le_div_of_nonneg_right hAB_le_K (by positivity)
      _ ≤ K / ε ^ K := div_le_div_of_nonneg_left hK.le (Real.rpow_pos_of_pos hε0 K) hrpow_BA
      _ ≤ (sz x : ℝ) := hsz
  have hcle1 : c ≤ η ^ K₁ / K₁ := by
    have hpow_ratio : ε ^ K / K ≤ ε ^ (B * A) / (A * B ^ A) :=
      div_le_div₀ (by positivity) hrpow_BA (by positivity) hAB_le_K
    have hstep2 : ε ^ (B * A) / (A * B ^ A) = η ^ A / A := by rw [hηA_eq]; ring
    have hstep3 : η ^ A / A ≤ η ^ K₁ / K₁ := div_le_div₀ (by positivity) hpow_ge hK₁ hK1_le_A
    exact hcle.trans (hpow_ratio.trans (hstep2 ▸ hstep3))
  exact f₂₃ x ε hε0 hε1 hsz2 η hη0 hη1 hη_le (f₁₂ x η hη0 hη1 hsz1 c hc0 hc1 hcle1 hp₁)

/-- Power-law implication: if `P₁ x c → P₂ x (M * c ^ α)` for `c ∈ (0, 1)` with constants
`1 ≤ M` and `0 < α`, then `PolyImplies sz P₁ P₂` holds with
`K = max (1 / α + 1) (max 2 (M ^ (1 / α)))`. -/
theorem polyImplies_of_power_law {α : Type*} (sz : α → ℕ) (P₁ P₂ : α → ℝ → Prop)
    (hmono₂ : ∀ x c₁ c₂, 0 < c₁ → c₁ ≤ c₂ → c₂ ≤ 1 → P₂ x c₁ → P₂ x c₂)
    {M a : ℝ} (hM : 1 ≤ M) (ha : 0 < a)
    (himpl : ∀ x c, 0 < c → c < 1 → P₁ x c → P₂ x (M * c ^ a)) :
    PolyImplies sz P₁ P₂ := by
  let K : ℝ := max (1 / a + 1) (max 2 (M ^ (1 / a)))
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hK2 : 2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_a : 1 / a + 1 ≤ K := le_max_left _ _
  have hK_M : M ^ (1 / a) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, hK, fun x ε hε0 hε1 _ c hc0 _ hcle hp₁ ↦ ?_⟩
  have hεK_le1 : ε ^ K ≤ 1 := Real.rpow_le_one hε0.le hε1 hK.le
  have hc_lt1 : c < 1 := by
    have h1 : ε ^ K / K ≤ 1 / 2 := div_le_div₀ zero_le_one hεK_le1 (by norm_num) hK2; linarith
  have hMc_pos : 0 < M * c ^ a := mul_pos (by linarith) (Real.rpow_pos_of_pos hc0 a)
  have hMc_le : M * c ^ a ≤ ε := by
    have hpow_c : c ^ a ≤ (ε ^ K / K) ^ a := Real.rpow_le_rpow hc0.le hcle ha.le
    have hK_inv : (1 / K) ^ a ≤ 1 / M := by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hK_M ha.le
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel ha.ne', Real.rpow_one] at h2
      rw [Real.div_rpow zero_le_one hK.le, Real.one_rpow]
      exact one_div_le_one_div_of_le (by linarith) h2
    have hKa : 1 ≤ K * a := by
      have : 1 / a ≤ K := le_trans (by linarith) hK_a
      calc 1 = (1 / a) * a := by field_simp
        _ ≤ K * a := mul_le_mul_of_nonneg_right this ha.le
    have hε_pow : (ε ^ K) ^ a ≤ ε := by
      rw [← Real.rpow_mul hε0.le]
      simpa using Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hKa
    calc M * c ^ a ≤ M * (ε ^ K / K) ^ a := mul_le_mul_of_nonneg_left hpow_c (by linarith)
      _ = M * ((ε ^ K) ^ a * (1 / K) ^ a) := by
          rw [div_eq_mul_one_div, Real.mul_rpow (Real.rpow_nonneg hε0.le K) (by positivity)]
      _ ≤ M * (ε * (1 / M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hε_pow hK_inv (by positivity) hε0.le) (by linarith)
      _ = ε := by field_simp
  exact hmono₂ x (M * c ^ a) ε hMc_pos hMc_le hε1 (himpl x c hc0 hc_lt1 hp₁)

end PolynomialEquivalence

namespace SymUniform

/-- Unbundled polynomial equivalence for properties on symmetric `k`-uniform tuple hypergraphs
over arbitrary nonempty finite vertex types `V : Type` (sized by `Fintype.card V`). -/
def ArePolynomiallyEquivalent {k : ℕ}
    (P₁ P₂ : ∀ {V : Type} [Fintype V] [Nonempty V], SymUniform k V → ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V] [Nonempty V] (H : SymUniform k V) (ε : ℝ),
    0 < ε → ε ≤ 1 → K / ε ^ K ≤ (Fintype.card V : ℝ) →
      (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ H c → P₂ H ε) ∧
        (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₂ H c → P₁ H ε)

/-- Unbundled pairwise polynomial equivalence for a finite family of hypergraph properties. -/
def ArePairwisePolynomiallyEquivalent {k m : ℕ}
    (P : Fin m → ∀ {V : Type} [Fintype V] [Nonempty V], SymUniform k V → ℝ → Prop) : Prop :=
  ∀ i j : Fin m, ArePolynomiallyEquivalent (P i) (P j)

/-- Unbundled one-directional polynomial implication for hypergraph properties. -/
def PolyImplies {k : ℕ}
    (P₁ P₂ : ∀ {V : Type} [Fintype V] [Nonempty V], SymUniform k V → ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V] [Nonempty V] (H : SymUniform k V) (ε : ℝ),
    0 < ε → ε ≤ 1 → K / ε ^ K ≤ (Fintype.card V : ℝ) →
      ∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ H c → P₂ H ε

private structure SymObj (k : ℕ) where
  V : Type
  [fin : Fintype V]
  [ne : Nonempty V]
  H : SymUniform k V

private def symSize {k : ℕ} (X : SymObj k) : ℕ := @Fintype.card X.V X.fin

private def liftProp {k : ℕ}
    (P : ∀ {V : Type} [Fintype V] [Nonempty V], SymUniform k V → ℝ → Prop)
    (X : SymObj k) (c : ℝ) : Prop := @P X.V X.fin X.ne X.H c

private lemma polyImplies_eq_lift {k : ℕ}
    (P₁ P₂ : ∀ {V : Type} [Fintype V] [Nonempty V], SymUniform k V → ℝ → Prop) :
    PolyImplies P₁ P₂ ↔ Hypergraph.PolyImplies (@symSize k) (liftProp P₁) (liftProp P₂) := by
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, fun X ε hε0 hε1 hsz c hc0 hc1 hcle hp ↦
      @h X.V X.fin X.ne X.H ε hε0 hε1 hsz c hc0 hc1 hcle hp⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, fun {V} _ _ H ε hε0 hε1 hsz c hc0 hc1 hcle hp ↦
      h ⟨V, H⟩ ε hε0 hε1 hsz c hc0 hc1 hcle hp⟩

private lemma arePolynomiallyEquivalent_eq_lift {k : ℕ}
    (P₁ P₂ : ∀ {V : Type} [Fintype V] [Nonempty V], SymUniform k V → ℝ → Prop) :
    ArePolynomiallyEquivalent P₁ P₂ ↔
      Hypergraph.ArePolynomiallyEquivalent (@symSize k) (liftProp P₁) (liftProp P₂) := by
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, fun X ε hε0 hε1 hsz ↦ @h X.V X.fin X.ne X.H ε hε0 hε1 hsz⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, fun {V} _ _ H ε hε0 hε1 hsz ↦ h ⟨V, H⟩ ε hε0 hε1 hsz⟩

/-- The four order-`d` quasirandomness properties on symmetric `k`-uniform tuple hypergraphs:
`(0)` small `d`-discrepancy, `(1)` counting all `d`-linear `k`-graphs, `(2)` small upper count
of `towsnerGraph k d`, and `(3)` small `towsnerGraph k d`-deviation. -/
def towsnerProp (k d : ℕ) :
    Fin 4 → ∀ {V : Type} [Fintype V] [Nonempty V], SymUniform k V → ℝ → Prop
  | 0, _, _, _, H, c => H.discrepancy d ≤ c
  | 1, _, _, _, H, c => ∀ (n : ℕ) (F : TauCeti.UniformHypergraph k (Fin n)),
      F.IsLinearOfOrder d → |H.homDensity F - H.edgeDensity ^ #F.edges| ≤ (#F.edges : ℝ) * c
  | 2, _, _, _, H, c => H.homDensity (TauCeti.UniformHypergraph.towsnerGraph k d) ≤
      H.edgeDensity ^ #(TauCeti.UniformHypergraph.towsnerGraph k d).edges + c
  | 3, _, _, _, H, c => weightedHomDensity (TauCeti.UniformHypergraph.towsnerGraph k d)
      (fun x ↦ H.indicator x - H.edgeDensity) ≤ c

/-- `towsnerProp k d 1` (quantifying over `Fin n` patterns) is equivalent to quantifying over
arbitrary finite types `U : Type`. -/
theorem towsnerProp_one_iff_forall_fintype {k d : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (H : SymUniform k V) (c : ℝ) :
    towsnerProp k d 1 H c ↔
      ∀ (U : Type) [Fintype U] (F : TauCeti.UniformHypergraph k U),
        F.IsLinearOfOrder d → |H.homDensity F - H.edgeDensity ^ #F.edges| ≤ (#F.edges : ℝ) * c := by
  refine ⟨fun h U _ F hF ↦ ?_, fun h n F hF ↦ h (Fin n) F hF⟩
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have h1 := h (Fintype.card U) (F.mapEquiv e)
    ((TauCeti.UniformHypergraph.isLinearOfOrder_mapEquiv_iff e F).mpr hF)
  simpa [SymUniform.homDensity_mapEquiv, TauCeti.UniformHypergraph.card_edges_mapEquiv] using h1

private theorem towsnerProp_mono {k d : ℕ} (i : Fin 4) {V : Type} [Fintype V] [Nonempty V]
    (H : SymUniform k V) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    towsnerProp k d i H c₁ → towsnerProp k d i H c₂ := by
  fin_cases i
  · exact fun h ↦ h.trans hc
  · intro h n F hF; exact (h n F hF).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  · exact fun h ↦ h.trans (add_le_add_right hc _)
  · exact fun h ↦ h.trans hc

private theorem towsner_polyImplies_cycle {k d : ℕ} (hdk : d < k) :
    PolyImplies (towsnerProp k d 0) (towsnerProp k d 1) ∧
    PolyImplies (towsnerProp k d 1) (towsnerProp k d 2) ∧
    PolyImplies (towsnerProp k d 2) (towsnerProp k d 3) ∧
    PolyImplies (towsnerProp k d 3) (towsnerProp k d 0) := by
  simp only [polyImplies_eq_lift]
  have h01 : Hypergraph.PolyImplies (@symSize k)
      (liftProp (towsnerProp k d 0)) (liftProp (towsnerProp k d 1)) := by
    refine Hypergraph.polyImplies_of_power_law _ _ _ (fun X _ _ _ hle _ ↦
        @towsnerProp_mono k d 1 X.V X.fin X.ne X.H _ _ hle) le_rfl zero_lt_one
        fun X c _ _ h0 n F hF ↦ ?_
    simpa only [Real.rpow_one, one_mul] using
      (@abs_homDensity_sub_pow_le_card_edges_mul_discrepancy k d hdk (Fin n) X.V
        inferInstance X.fin X.ne F hF X.H).trans
        (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _))
  have h12 : Hypergraph.PolyImplies (@symSize k)
      (liftProp (towsnerProp k d 1)) (liftProp (towsnerProp k d 2)) := by
    let m : ℝ := ((2 ^ (k.choose d) : ℕ) : ℝ)
    have hm1 : 1 ≤ m := Nat.one_le_cast.mpr (Nat.one_le_pow _ 2 zero_lt_two)
    refine Hypergraph.polyImplies_of_power_law _ _ _ (fun X _ _ _ hle _ ↦
        @towsnerProp_mono k d 2 X.V X.fin X.ne X.H _ _ hle) hm1 zero_lt_one fun X c _ _ h1 ↦ ?_
    have hM := (@towsnerProp_one_iff_forall_fintype k d X.V X.fin X.ne X.H c).mp h1
      (TauCeti.UniformHypergraph.towsnerVertex k d)
      (TauCeti.UniformHypergraph.towsnerGraph k d)
      (TauCeti.UniformHypergraph.towsnerGraph_isLinearOfOrder k d)
    have hle := (le_abs_self _).trans hM
    rw [TauCeti.UniformHypergraph.card_edges_towsnerGraph hdk] at hle
    change @homDensity k _ X.V inferInstance X.fin
        (TauCeti.UniformHypergraph.towsnerGraph k d) X.H ≤
      @edgeDensity k X.V X.fin X.H ^ #(TauCeti.UniformHypergraph.towsnerGraph k d).edges +
        m * c ^ (1 : ℝ)
    rw [Real.rpow_one, TauCeti.UniformHypergraph.card_edges_towsnerGraph hdk]
    change @homDensity k _ X.V inferInstance X.fin
        (TauCeti.UniformHypergraph.towsnerGraph k d) X.H -
      @edgeDensity k X.V X.fin X.H ^ (2 ^ k.choose d) ≤ m * c at hle
    linarith
  have h23 : Hypergraph.PolyImplies (@symSize k)
      (liftProp (towsnerProp k d 2)) (liftProp (towsnerProp k d 3)) := by
    let M : ℝ := (2 : ℝ) ^ (2 ^ (k.choose d + 1))
    let a : ℝ := (1 : ℝ) / ((2 ^ (k.choose d) : ℕ) : ℝ)
    have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
    have ha0 : 0 < a := by positivity
    refine Hypergraph.polyImplies_of_power_law _ _ _ (fun X _ _ _ hle _ ↦
        @towsnerProp_mono k d 3 X.V X.fin X.ne X.H _ _ hle) hM1 ha0 fun X c _ _ h2 ↦ ?_
    change @homDensity k _ X.V inferInstance X.fin
        (TauCeti.UniformHypergraph.towsnerGraph k d) X.H ≤
      @edgeDensity k X.V X.fin X.H ^ #(TauCeti.UniformHypergraph.towsnerGraph k d).edges + c at h2
    rw [TauCeti.UniformHypergraph.card_edges_towsnerGraph hdk] at h2
    exact @weightedHomDensity_towsnerGraph_sub_le k d hdk X.V X.fin X.ne X.H c h2
  have h30 : Hypergraph.PolyImplies (@symSize k)
      (liftProp (towsnerProp k d 3)) (liftProp (towsnerProp k d 0)) := by
    let a : ℝ := (1 : ℝ) / ((2 ^ (k.choose d) : ℕ) : ℝ)
    have ha0 : 0 < a := by positivity
    refine Hypergraph.polyImplies_of_power_law _ _ _ (fun X _ _ _ hle _ ↦
        @towsnerProp_mono k d 0 X.V X.fin X.ne X.H _ _ hle) le_rfl ha0 fun X c _ _ h3 ↦ ?_
    cases X with
    | mk V H =>
      let f : (Fin k → V) → ℝ := fun x ↦ H.indicator x - H.edgeDensity
      have hcut : H.discrepancy d ≤ towsnerNorm d f := by
        rw [discrepancy_def]; exact cutNorm_le_towsnerNorm hdk f
      have hdiag : towsnerDiag d f ≤ c := by
        rw [towsnerDiag_eq_weightedHomDensity hdk H.isSymmetricTupleFun_indicator_sub_edgeDensity]
        exact h3
      have hnorm : towsnerNorm d f ≤ c ^ a := by
        rw [towsnerNorm_def]
        exact Real.rpow_le_rpow (towsnerDiag_nonneg hdk.le f) hdiag ha0.le
      change H.discrepancy d ≤ 1 * c ^ a
      rw [one_mul]; exact hcut.trans hnorm
  exact ⟨h01, h12, h23, h30⟩

/-- **Towsner's Quantitative Equivalence for Order-`d` Quasirandomness**: for `d < k`, the four
properties `towsnerProp k d` are pairwise polynomially equivalent. -/
theorem towsner_equivalence {k d : ℕ} (hdk : d < k) :
    ArePairwisePolynomiallyEquivalent (towsnerProp k d) := by
  obtain ⟨h01, h12, h23, h30⟩ := towsner_polyImplies_cycle (k := k) (d := d) hdk
  simp only [polyImplies_eq_lift] at h01 h12 h23 h30
  have hrefl (i : Fin 4) : Hypergraph.PolyImplies (@symSize k)
      (liftProp (towsnerProp k d i)) (liftProp (towsnerProp k d i)) :=
    Hypergraph.polyImplies_refl (@symSize k) _ fun X _ _ _ hle _ ↦
      @towsnerProp_mono k d i X.V X.fin X.ne X.H _ _ hle
  have h02 := Hypergraph.polyImplies_trans (@symSize k) h01 h12
  have h03 := Hypergraph.polyImplies_trans (@symSize k) h02 h23
  have h13 := Hypergraph.polyImplies_trans (@symSize k) h12 h23
  have h10 := Hypergraph.polyImplies_trans (@symSize k) h13 h30
  have h20 := Hypergraph.polyImplies_trans (@symSize k) h23 h30
  have h21 := Hypergraph.polyImplies_trans (@symSize k) h20 h01
  have h31 := Hypergraph.polyImplies_trans (@symSize k) h30 h01
  have h32 := Hypergraph.polyImplies_trans (@symSize k) h31 h12
  intro i j
  rw [arePolynomiallyEquivalent_eq_lift, Hypergraph.arePolynomiallyEquivalent_iff_polyImplies]
  fin_cases i <;> fin_cases j
  · exact ⟨hrefl 0, hrefl 0⟩
  · exact ⟨h01, h10⟩
  · exact ⟨h02, h20⟩
  · exact ⟨h03, h30⟩
  · exact ⟨h10, h01⟩
  · exact ⟨hrefl 1, hrefl 1⟩
  · exact ⟨h12, h21⟩
  · exact ⟨h13, h31⟩
  · exact ⟨h20, h02⟩
  · exact ⟨h21, h12⟩
  · exact ⟨hrefl 2, hrefl 2⟩
  · exact ⟨h23, h32⟩
  · exact ⟨h30, h03⟩
  · exact ⟨h31, h13⟩
  · exact ⟨h32, h23⟩
  · exact ⟨hrefl 3, hrefl 3⟩

end SymUniform
end Hypergraph

/-! ### Section 3: Concrete non-degenerate witnesses and joint non-vacuity checks -/

namespace Hypergraph
section Witnesses

/-- Concrete `k = 3`, `d = 2` verification of `towsnerGraph` invariants: `6` vertices, `8` edges,
`2`-linearity, and isomorphism with iterated `I`-doubling. -/
theorem towsnerGraph_three_two_witness :
    Fintype.card (TauCeti.UniformHypergraph.towsnerVertex 3 2) = 6 ∧
      #(TauCeti.UniformHypergraph.towsnerGraph 3 2).edges = 8 ∧
      (TauCeti.UniformHypergraph.towsnerGraph 3 2).IsLinearOfOrder 2 ∧
      ∀ (L : List (Finset (Fin 3))), L.Nodup → (∀ B : Finset (Fin 3), B ∈ L ↔ #B = 2) →
        (PartiteHypergraph.iteratedDoubling 3 L).toUniformHypergraph.IsIso
          (TauCeti.UniformHypergraph.towsnerGraph 3 2) :=
  ⟨by rw [TauCeti.UniformHypergraph.card_towsnerVertex]; decide,
   by rw [TauCeti.UniformHypergraph.card_edges_towsnerGraph (by omega)]; decide,
   TauCeti.UniformHypergraph.towsnerGraph_isLinearOfOrder 3 2,
   fun L hL hmem ↦ PartiteHypergraph.iteratedDoubling_isIso_towsnerGraph L hL hmem⟩

/-- Joint non-vacuity witness for `SymUniform.towsner_equivalence`: for every `k, d` with `d < k`,
every `K : ℝ`, and every `ε > 0`, there exists a nonempty finite vertex type `Fin N` with
`K / ε ^ K ≤ N` and a symmetric `k`-uniform tuple hypergraph `H : SymUniform k (Fin N)` with
`0 < H.edgeDensity < 1` satisfying all four properties `SymUniform.towsnerProp k d` at threshold
`ε`. -/
theorem exists_nontrivial_towsner_witness {k d : ℕ} (hdk : d < k) {K ε : ℝ} (hε0 : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N) (H : SymUniform k (Fin N)),
      K / ε ^ K ≤ (N : ℝ) ∧
        0 < H.edgeDensity ∧ H.edgeDensity < 1 ∧
        ∀ i : Fin 4, SymUniform.towsnerProp k d i H ε := by
  let c₀ : ℕ := Nat.ceil (K / ε ^ K); let c₁ : ℕ := Nat.ceil (1 / ε)
  let p₂ : ℕ := 2 ^ (k.choose d + 1); let N : ℕ := c₀ + p₂ * c₁ + 4
  have hk1 : 1 ≤ k := by omega
  have hN4 : 4 ≤ N := by dsimp [N]; omega
  have hN0 : NeZero N := ⟨by omega⟩
  have hc0_le : c₀ ≤ N := by dsimp [N]; omega
  have hN_ge : K / ε ^ K ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hc0_le)
  let diagTuple : Fin k → Fin N := fun _ ↦ ⟨0, by omega⟩
  let H : SymUniform k (Fin N) :=
    { edgeSet := {x : Fin k → Fin N | x = diagTuple}
      isSymm' := fun x hx σ ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢; funext i; rw [Function.comp_apply, hx] }
  have hcardE : H.edgeCount = 1 := by
    rw [SymUniform.edgeCount_def, Nat.card_eq_fintype_card]
    have huniq : Unique H.edgeSet :=
      { default := ⟨diagTuple, Set.mem_ofPred_eq.mpr rfl⟩
        uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (Set.mem_ofPred_eq.mp hx) }
    exact Fintype.card_unique
  have hdens : H.edgeDensity = 1 / (N : ℝ) ^ k := by
    rw [SymUniform.edgeDensity_def, hcardE, Nat.cast_one, Fintype.card_fin]
  have hdens_pos : 0 < H.edgeDensity := by
    rw [hdens]; exact one_div_pos.mpr (pow_pos (by positivity) k)
  have hdens_lt1 : H.edgeDensity < 1 := by
    rw [hdens, div_lt_one (pow_pos (by positivity) k)]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    calc (1 : ℝ) < 2 := by norm_num
      _ ≤ (N : ℝ) := hN2
      _ ≤ (N : ℝ) ^ k := le_self_pow₀ (by linarith) (by omega)
  have hdisc_le : H.discrepancy d ≤ 2 / (N : ℝ) ^ k := by
    classical
    rw [SymUniform.discrepancy_def, cutNorm_le_iff]; intro S
    refine (Finset.abs_expect_le _ _).trans ?_
    calc (𝔼 x : Fin k → Fin N, |((H.indicator x - H.edgeDensity) *
            ∏ B : {B : Finset (Fin k) // B.card = d},
              if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0)|)
        ≤ 𝔼 x : Fin k → Fin N, |H.indicator x - H.edgeDensity| := by
          refine Finset.expect_le_expect fun x _ ↦ ?_; rw [abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_; rw [Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by split_ifs <;> norm_num
      _ ≤ 𝔼 x : Fin k → Fin N, (H.indicator x + H.edgeDensity) :=
          Finset.expect_le_expect fun x _ ↦ (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (H.indicator_nonneg x), abs_of_nonneg H.edgeDensity_nonneg])
      _ = 2 * H.edgeDensity := by
          rw [Finset.expect_add_distrib, ← H.edgeDensity_eq_expect_indicator, Fintype.expect_const]
          ring
      _ = 2 / (N : ℝ) ^ k := by rw [hdens]; ring
  have h2N_le : 2 / (N : ℝ) ^ k ≤ ε / (2 ^ (k.choose d)) := by
    have hNk : (2 ^ (k.choose d + 1) : ℝ) / ε ≤ (N : ℝ) := by
      have h1 : (1 / ε : ℝ) ≤ c₁ := Nat.le_ceil _
      have hp2c1 : p₂ * c₁ ≤ N := by dsimp [N]; omega
      have hprod : (p₂ : ℝ) * (1 / ε) ≤ (N : ℝ) :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by exact_mod_cast hp2c1)
      have heq : (2 : ℝ) ^ (k.choose d + 1) / ε = (p₂ : ℝ) * (1 / ε) := by
        dsimp [p₂]; push_cast; ring
      rwa [heq]
    have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ k :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ N)) (by omega)
    have h2 : (2 ^ (k.choose d + 1) : ℝ) / ε ≤ (N : ℝ) ^ k := hNk.trans hN_pow
    rw [pow_succ'] at h2
    have hpos1 : 0 < (N : ℝ) ^ k := pow_pos (by positivity) k
    have hpos2 : 0 < (2 : ℝ) ^ (k.choose d) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]; rw [div_le_iff₀ hε0] at h2; nlinarith
  have hdisc0 : H.discrepancy d ≤ ε / (2 ^ (k.choose d)) := hdisc_le.trans h2N_le
  have hdisc_eps : H.discrepancy d ≤ ε :=
    hdisc0.trans (div_le_self hε0.le (by exact_mod_cast Nat.one_le_pow _ 2 zero_lt_two))
  have hdev_eps : weightedHomDensity (TauCeti.UniformHypergraph.towsnerGraph k d)
      (fun x ↦ H.indicator x - H.edgeDensity) ≤ ε := by
    classical
    rw [← towsnerDiag_eq_weightedHomDensity hdk H.isSymmetricTupleFun_indicator_sub_edgeDensity,
      towsnerDiag_def, towsnerInner_def]
    let σ₀ : {B : Finset (Fin k) // B.card = d} → Bool := fun _ ↦ false
    have hprod_le (x : TauCeti.UniformHypergraph.towsnerVertex k d → Fin N) :
        (∏ σ : {B : Finset (Fin k) // B.card = d} → Bool,
            (H.indicator (towsnerTuple x σ) - H.edgeDensity)) ≤
          |H.indicator (towsnerTuple x σ₀) - H.edgeDensity| := by
      refine (le_abs_self _).trans ?_
      rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
          fun _ _ ↦ H.abs_indicator_sub_edgeDensity_le_one _)
    have hexp_marg :
        (𝔼 x : TauCeti.UniformHypergraph.towsnerVertex k d → Fin N,
            |H.indicator (towsnerTuple x σ₀) - H.edgeDensity|) =
          𝔼 y : Fin k → Fin N, |H.indicator y - H.edgeDensity| := by
      let W := {v : TauCeti.UniformHypergraph.towsnerVertex k d // v.2 ≠ fun _ ↦ false}
      let _ : Fintype W := Fintype.ofFinite W
      let vsEquiv : TauCeti.UniformHypergraph.towsnerVertex k d ≃ Fin k ⊕ W :=
        { toFun := fun v ↦ if h : v.2 = fun _ ↦ false then Sum.inl v.1 else Sum.inr ⟨v, h⟩
          invFun := fun s ↦ match s with | Sum.inl j => ⟨j, fun _ ↦ false⟩ | Sum.inr v => v.val
          left_inv := fun v ↦ by
            by_cases h : v.2 = fun _ ↦ false
            · simp only [h, ↓reduceDIte]; exact Sigma.ext rfl (heq_of_eq h.symm)
            · simp only [h, ↓reduceDIte]
          right_inv := fun s ↦ by
            rcases s with j | ⟨v, hv⟩
            · simp only [↓reduceDIte]
            · simp only [hv, ↓reduceDIte] }
      let evalS : (Fin k → Fin N) → (W → Fin N) → (Fin k ⊕ W) → Fin N := fun y z s ↦
        match s with | Sum.inl j => y j | Sum.inr w => z w
      let eX : ((Fin k → Fin N) × (W → Fin N)) ≃
          (TauCeti.UniformHypergraph.towsnerVertex k d → Fin N) :=
        { toFun := fun ⟨y, z⟩ v ↦ evalS y z (vsEquiv v)
          invFun := fun x ↦ (towsnerTuple x σ₀, fun w ↦ x w.val)
          left_inv := fun ⟨y, z⟩ ↦ Prod.ext
            (funext fun j ↦ by
              have hvs : vsEquiv ⟨j, fun _ ↦ false⟩ = Sum.inl j := by
                simp only [vsEquiv, Equiv.coe_fn_mk, ↓reduceDIte]
              change evalS y z (vsEquiv ⟨j, fun _ ↦ false⟩) = y j; rw [hvs])
            (funext fun w ↦ by
              have hvs : vsEquiv w.val = Sum.inr w := by
                simp only [vsEquiv, Equiv.coe_fn_mk, w.property, ↓reduceDIte]; rfl
              change evalS y z (vsEquiv w.val) = z w; rw [hvs])
          right_inv := fun x ↦ funext fun v ↦ by
            by_cases h : v.2 = fun _ ↦ false
            · have hvs : vsEquiv v = Sum.inl v.1 := by
                simp only [vsEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte]
              change evalS _ _ (vsEquiv v) = x v
              rw [hvs]; simp only [evalS, towsnerTuple_apply, σ₀]
              congr 1; exact Sigma.ext rfl (heq_of_eq h.symm)
            · have hvs : vsEquiv v = Sum.inr ⟨v, h⟩ := by
                simp only [vsEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte]
              change evalS _ _ (vsEquiv v) = x v; rw [hvs] }
      have hcongr (p : (Fin k → Fin N) × (W → Fin N)) :
          |H.indicator p.1 - H.edgeDensity| =
            |H.indicator (towsnerTuple (eX p) σ₀) - H.edgeDensity| := by
        have hy : towsnerTuple (eX p) σ₀ = p.1 := by
          funext j
          have hvs : vsEquiv ⟨j, fun _ ↦ false⟩ = Sum.inl j := by
            simp only [vsEquiv, Equiv.coe_fn_mk, ↓reduceDIte]
          change evalS p.1 p.2 (vsEquiv ⟨j, fun _ ↦ false⟩) = p.1 j; rw [hvs]
        rw [hy]
      rw [← Fintype.expect_equiv eX _ _ hcongr, ← Finset.univ_product_univ, Finset.expect_product]
      exact Finset.expect_congr rfl fun y _ ↦ Fintype.expect_const |H.indicator y - H.edgeDensity|
    have hmean_le : (𝔼 y : Fin k → Fin N, |H.indicator y - H.edgeDensity|) ≤ 2 / (N : ℝ) ^ k := by
      calc (𝔼 y : Fin k → Fin N, |H.indicator y - H.edgeDensity|)
          ≤ 𝔼 y : Fin k → Fin N, (H.indicator y + H.edgeDensity) :=
            Finset.expect_le_expect fun y _ ↦ (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (H.indicator_nonneg y), abs_of_nonneg H.edgeDensity_nonneg])
        _ = 2 * H.edgeDensity := by
            rw [Finset.expect_add_distrib, ← H.edgeDensity_eq_expect_indicator,
              Fintype.expect_const]
            ring
        _ = 2 / (N : ℝ) ^ k := by rw [hdens]; ring
    calc (𝔼 x : TauCeti.UniformHypergraph.towsnerVertex k d → Fin N,
            ∏ σ : {B : Finset (Fin k) // B.card = d} → Bool,
              (H.indicator (towsnerTuple x σ) - H.edgeDensity))
        ≤ 𝔼 x : TauCeti.UniformHypergraph.towsnerVertex k d → Fin N,
            |H.indicator (towsnerTuple x σ₀) - H.edgeDensity| :=
          Finset.expect_le_expect fun x _ ↦ hprod_le x
      _ = 𝔼 y : Fin k → Fin N, |H.indicator y - H.edgeDensity| := hexp_marg
      _ ≤ 2 / (N : ℝ) ^ k := hmean_le
      _ ≤ ε / (2 ^ (k.choose d)) := h2N_le
      _ ≤ ε := div_le_self hε0.le (by exact_mod_cast Nat.one_le_pow _ 2 zero_lt_two)
  refine ⟨N, hN0, H, hN_ge, hdens_pos, hdens_lt1, fun i ↦ ?_⟩
  fin_cases i
  · exact hdisc_eps
  · intro n F hF
    exact (SymUniform.abs_homDensity_sub_pow_le_card_edges_mul_discrepancy hdk F hF H).trans
      (mul_le_mul_of_nonneg_left hdisc_eps (Nat.cast_nonneg _))
  · have hlin := SymUniform.abs_homDensity_sub_pow_le_card_edges_mul_discrepancy hdk
      (TauCeti.UniformHypergraph.towsnerGraph k d)
      (TauCeti.UniformHypergraph.towsnerGraph_isLinearOfOrder k d) H
    have hcard : (#(TauCeti.UniformHypergraph.towsnerGraph k d).edges : ℝ) = 2 ^ (k.choose d) := by
      rw [TauCeti.UniformHypergraph.card_edges_towsnerGraph hdk]; push_cast; rfl
    have hle := (le_abs_self _).trans hlin; rw [hcard] at hle
    have hmul : (2 : ℝ) ^ (k.choose d) * H.discrepancy d ≤ ε :=
      (mul_le_mul_of_nonneg_left hdisc0 (by positivity)).trans_eq (by
        have hne : (2 : ℝ) ^ (k.choose d) ≠ 0 := by positivity
        field_simp)
    change H.homDensity (TauCeti.UniformHypergraph.towsnerGraph k d) ≤
      H.edgeDensity ^ #(TauCeti.UniformHypergraph.towsnerGraph k d).edges + ε
    linarith
  · exact hdev_eps

end Witnesses
end Hypergraph
