module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Minimum Size of Linear Sets and Projective-Line Function-Graph Representations

Projective-line function-graph API for $F$-linear sets in $\mathbb{P}_E(E \times E)$, unique
$q$-polynomial representation of $F$-linear endomorphisms of a finite field extension $E / F$, and
the **De Beule–Van de Voorde (2019) Minimum Size Theorem** with its higher-dimensional corollary
and concrete sharpness witnesses.

## Main declarations

* `Projectivization.finrank_linearMap_graph`
* `Projectivization.exists_linearEquiv_eq_graph_of_notMem`
* `LinearMap.existsUnique_coeff_sum_pow_natCard`
* `LinearMap.existsUnique_qLinearizedMap_eval_eq`
* `Projectivization.sum_pow_finrank_inter_linePencil_sub`
* `Projectivization.sum_pow_finrank_inter_linePencil_eq`
* `Projectivization.pow_add_one_le_ncard_linearSet_of_weight_one`
* `Projectivization.pow_add_qSum_le_ncard_linearSet_of_weight_one`
* `Projectivization.exists_sharp_minimumSize_galoisField_two_two`
* `Projectivization.exists_lt_minimumSize_without_weight_one_galoisField_two_two`

## References

* Vito Napolitano, Olga Polverino, Paolo Santonastaso, Ferdinando Zullo, *Classifications and
  constructions of minimum size linear sets*, arXiv:2201.02003 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization
open Polynomial

/-! ### 1. Projective-Line Function-Graph Linear Sets -/

namespace Projectivization

section FunctionGraph

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

private lemma mk_one_injective :
    Function.Injective (fun y : E ↦ mk E ((1 : E), y) (by simp)) := fun _ _ h ↦ by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
  have hc1 : c = 1 := by simpa using congrArg Prod.fst hc
  simpa [hc1] using (congrArg Prod.snd hc).symm

private lemma exists_mk_one_eq_of_ne_zero_one {P : ℙ E (E × E)}
    (hP : P ≠ mk E ((0 : E), (1 : E)) (by simp)) :
    ∃ y : E, mk E ((1 : E), y) (by simp) = P := by
  induction P using ind with | h v hv =>
  rcases v with ⟨a, b⟩
  have ha0 : a ≠ 0 := fun ha ↦ by
    subst ha; exact hP ((mk_eq_mk_iff' E _ _ hv (by simp)).mpr ⟨b, by simp⟩)
  exact ⟨a⁻¹ * b, (mk_eq_mk_iff' E _ _ (by simp) hv).mpr
    ⟨a⁻¹, Prod.ext (by simp [inv_mul_cancel₀ ha0]) (by simp)⟩⟩

/-- The $F$-vector dimension of `LinearMap.graph f` for $f : E \to_F E$ equals $[E : F]$. -/
theorem finrank_linearMap_graph (f : E →ₗ[F] E) :
    Module.finrank F (LinearMap.graph f) = Module.finrank F E := by
  let e : LinearMap.graph f ≃ₗ[F] E :=
    { toFun := fun p ↦ p.val.1
      invFun := fun x ↦ ⟨(x, f x), (LinearMap.mem_graph_iff f _).mpr rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦
        Subtype.ext (Prod.ext rfl ((LinearMap.mem_graph_iff f (x, y)).mp h).symm) }
  exact e.finrank_eq

/-- The point at infinity `[(0, 1)]` never lies in the linear set of `LinearMap.graph f`. -/
theorem mk_zero_one_notMem_linearSet_graph (f : E →ₗ[F] E) :
    mk E ((0 : E), (1 : E)) (by simp) ∉ linearSet E (LinearMap.graph f) := by
  rw [mk_mem_linearSet_iff]; rintro ⟨c, hc0, hmem⟩
  rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, LinearMap.mem_graph_iff,
    map_zero] at hmem
  exact hc0 hmem

/-- Slope dictionary for `LinearMap.graph f`: `[(1, d)]` belongs to
`linearSet E (LinearMap.graph f)` iff $d = f(x) / x$ for some nonzero $x \in E$. -/
theorem mk_one_mem_linearSet_graph_iff (f : E →ₗ[F] E) (d : E) :
    mk E ((1 : E), d) (by simp) ∈ linearSet E (LinearMap.graph f) ↔
      ∃ x : E, x ≠ 0 ∧ f x / x = d := by
  rw [mk_mem_linearSet_iff]
  refine ⟨fun ⟨x, hx0, hmem⟩ ↦ ?_, fun ⟨x, hx0, hdiv⟩ ↦ ⟨x, hx0, ?_⟩⟩
  · rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, LinearMap.mem_graph_iff] at hmem
    exact ⟨x, hx0, by rw [← hmem, mul_div_cancel_left₀ d hx0]⟩
  · rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, LinearMap.mem_graph_iff, mul_comm]
    exact ((div_eq_iff hx0).mp hdiv).symm

/-- Weight dictionary for `LinearMap.graph f`: the weight of `[(1, d)]` equals
$\dim_F \ker(f - d \cdot \mathrm{id})$. -/
theorem linearSetWeight_graph_mk_one (f : E →ₗ[F] E) (d : E) :
    linearSetWeight E (LinearMap.graph f) (mk E ((1 : E), d) (by simp)) =
      Module.finrank F (LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E))) := by
  rw [linearSetWeight_mk]
  let e : ↥(((E ∙ ((1 : E), d)).restrictScalars F) ⊓ LinearMap.graph f) ≃ₗ[F]
      ↥(LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E))) :=
    { toFun := fun p ↦ ⟨p.val.1, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          smul_eq_mul, sub_eq_zero]
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p.property.1
        have h1 : c = p.val.1 := by simpa using congrArg Prod.fst hc
        have h2 : c * d = p.val.2 := by simpa using congrArg Prod.snd hc
        rw [← (LinearMap.mem_graph_iff f p.val).mp p.property.2, ← h2, h1, mul_comm]⟩
      invFun := fun x ↦ ⟨(x.val, f x.val), ⟨by
        change (x.val, f x.val) ∈ E ∙ ((1 : E), d); rw [Submodule.mem_span_singleton]
        have hk := LinearMap.mem_ker.mp x.property
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          smul_eq_mul, sub_eq_zero] at hk
        exact ⟨x.val, Prod.ext (by simp) (by simp [hk, mul_comm])⟩,
        (LinearMap.mem_graph_iff f (x.val, f x.val)).mpr rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦
        Subtype.ext (Prod.ext rfl ((LinearMap.mem_graph_iff f (x, y)).mp h.2).symm) }
  exact e.finrank_eq

/-- Characterization of $K$-linearity of `LinearMap.graph f`: `LinearMap.graph f` is $K$-linear
iff `f` is $K$-linear on `E`. -/
theorem isLinearOver_graph_iff (K : IntermediateField F E) (f : E →ₗ[F] E) :
    IsLinearOver K (LinearMap.graph f) ↔ ∀ c ∈ K, ∀ x : E, f (c * x) = c * f x := by
  rw [isLinearOver_iff]
  refine ⟨fun h c hc x ↦ ?_, fun h c hc ⟨x, y⟩ hp ↦ ?_⟩
  · have hmem := h c hc (x, f x) ((LinearMap.mem_graph_iff f (x, f x)).mpr rfl)
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, LinearMap.mem_graph_iff] at hmem
    exact hmem.symm
  · have hp' : y = f x := (LinearMap.mem_graph_iff f (x, y)).mp hp
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, LinearMap.mem_graph_iff, hp']
    exact (h c hc x).symm

private noncomputable def lineCoordEquiv (hV : Module.finrank E V = 2)
    {P₀ P₁ : ℙ E V} (hne : P₁ ≠ P₀) : V ≃ₗ[E] E × E :=
  (basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pair_iff_ne.mpr hne)
    (by rw [Fintype.card_fin, hV])).equivFun.trans (LinearEquiv.finTwoArrow E E)

private lemma mapEquiv_lineCoordEquiv_pair (hV : Module.finrank E V = 2)
    {P₀ P₁ : ℙ E V} (hne : P₁ ≠ P₀) :
    mapEquiv (lineCoordEquiv hV hne) P₀ = mk E ((0 : E), (1 : E)) (by simp) ∧
    mapEquiv (lineCoordEquiv hV hne) P₁ = mk E ((1 : E), (0 : E)) (by simp) := by
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pair_iff_ne.mpr hne)
    (by rw [Fintype.card_fin, hV])
  have h0 : lineCoordEquiv hV hne P₀.rep = (0, 1) := by
    change (LinearEquiv.finTwoArrow E E) (b.equivFun P₀.rep) = (0, 1)
    rw [show P₀.rep = b 1 by simp [b]]; ext <;> simp [b.equivFun_apply]
  have h1 : lineCoordEquiv hV hne P₁.rep = (1, 0) := by
    change (LinearEquiv.finTwoArrow E E) (b.equivFun P₁.rep) = (1, 0)
    rw [show P₁.rep = b 0 by simp [b]]; ext <;> simp [b.equivFun_apply]
  refine ⟨?_, ?_⟩
  · rw [← (mapEquiv_mk (lineCoordEquiv hV hne) P₀.rep P₀.rep_ne_zero).symm.trans
      (congrArg _ P₀.mk_rep)]
    exact (mk_eq_mk_iff' E _ _ _ _).mpr ⟨1, by simp [h0]⟩
  · rw [← (mapEquiv_mk (lineCoordEquiv hV hne) P₁.rep P₁.rep_ne_zero).symm.trans
      (congrArg _ P₁.mk_rep)]
    exact (mk_eq_mk_iff' E _ _ _ _).mpr ⟨1, by simp [h1]⟩

private lemma exists_fst_subtype_graph {U : Submodule F (E × E)}
    (hinf : mk E ((0 : E), (1 : E)) (by simp) ∉ linearSet E U) :
    ∃ (S : Submodule F E) (eS : U ≃ₗ[F] S) (f : S →ₗ[F] E),
      S = LinearMap.range ((LinearMap.fst F E E).comp U.subtype) ∧
      (∀ x : S, ((x : E), f x) ∈ U) ∧
      ∀ p : U, eS.symm (eS p) = p ∧ ((eS p : E), f (eS p)) = p.val := by
  let π₁ : U →ₗ[F] E := (LinearMap.fst F E E).comp U.subtype
  have hπ₁_inj : Function.Injective π₁ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨⟨x, y⟩, hxy⟩ hx; change x = 0 at hx; subst hx
    by_contra hy0
    exact hinf ((mk_mem_linearSet_iff (by simp)).mpr
      ⟨y, fun h ↦ hy0 (Subtype.ext (Prod.ext rfl h)), by simpa using hxy⟩)
  let eS : U ≃ₗ[F] LinearMap.range π₁ := LinearEquiv.ofInjective π₁ hπ₁_inj
  let f : LinearMap.range π₁ →ₗ[F] E :=
    ((LinearMap.snd F E E).comp U.subtype).comp eS.symm.toLinearMap
  refine ⟨LinearMap.range π₁, eS, f, rfl, fun x ↦ ?_, fun p ↦ ⟨eS.symm_apply_apply p, ?_⟩⟩
  · have hfst : (eS.symm x : E × E).1 = (x : E) := congrArg Subtype.val (eS.apply_symm_apply x)
    rw [show ((x : E), f x) =
        (eS.symm x : E × E) from Prod.ext hfst.symm rfl]; exact (eS.symm x).property
  · refine Prod.ext rfl ?_
    change (eS.symm (eS p) : E × E).2 = p.val.2; rw [eS.symm_apply_apply]

/-- **Projective-line graph coordinatization**: given a $2$-dimensional $E$-space $V$, an
$F$-submodule $U \le V$ with $\dim_F U = [E : F]$, a point $P_0 \notin L_U$, and any second point
$P_1 \ne P_0$, there exist $e : V \simeq_E E \times E$ and $f : E \to_F E$ sending
$P_0 \mapsto [(0, 1)]$, $P_1 \mapsto [(1, 0)]$, and $U$ onto `LinearMap.graph f`. -/
theorem exists_linearEquiv_eq_graph_of_notMem [FiniteDimensional F E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F U = Module.finrank F E)
    {P₀ P₁ : ℙ E V} (hP₀ : P₀ ∉ linearSet E U) (hne : P₁ ≠ P₀) :
    ∃ (e : V ≃ₗ[E] E × E) (f : E →ₗ[F] E),
      mapEquiv e P₀ = mk E ((0 : E), (1 : E)) (by simp) ∧
      mapEquiv e P₁ = mk E ((1 : E), (0 : E)) (by simp) ∧
      U.map (e.restrictScalars F).toLinearMap = LinearMap.graph f := by
  let e := lineCoordEquiv hV hne; obtain ⟨he0, he1⟩ := mapEquiv_lineCoordEquiv_pair hV hne
  let U' : Submodule F (E × E) := U.map (e.restrictScalars F).toLinearMap
  have hP₀' : mk E ((0 : E), (1 : E)) (by simp) ∉ linearSet E U' := by
    rw [← linearSet_map_linearEquiv, ← he0]
    exact fun h ↦ hP₀ ((mapEquiv e).injective.mem_set_image.mp h)
  obtain ⟨S, eS, f₀, _, hf_mem, hp_eq⟩ := exists_fst_subtype_graph hP₀'
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq
    (eS.finrank_eq.symm.trans ((LinearEquiv.finrank_map_eq (e.restrictScalars F) U).trans hU))
  let f : E →ₗ[F] E :=
    f₀.comp (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ S hS_top.symm)).toLinearMap
  refine ⟨e, f, he0, he1, ?_⟩
  ext ⟨x, y⟩; rw [LinearMap.mem_graph_iff]
  refine ⟨fun hmem ↦ ?_, fun hy ↦ ?_⟩
  · have hpair := (hp_eq ⟨(x, y), hmem⟩).2
    have hxeq : (LinearEquiv.ofEq ⊤ S hS_top.symm) (Submodule.topEquiv.symm x) =
        eS ⟨(x, y), hmem⟩ := Subtype.ext (congrArg Prod.fst hpair).symm
    change y = f₀ ((LinearEquiv.ofEq ⊤ S hS_top.symm) (Submodule.topEquiv.symm x))
    rw [hxeq]; exact (congrArg Prod.snd hpair).symm
  · change y = f x at hy
    rw [hy]; exact hf_mem ((LinearEquiv.ofEq ⊤ S hS_top.symm) (Submodule.topEquiv.symm x))

end FunctionGraph

end Projectivization

/-! ### 2. Unique $q$-Polynomial Representation of $F$-Linear Endomorphisms -/

namespace LinearMap

section QPolynomialRepresentation

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private noncomputable def evalQLinearizedHom [Finite F] : E[X] →ₗ[F] (E →ₗ[F] E) where
  toFun g := (Polynomial.isQLinearized_qLinearizedMap (Nat.card F) g).evalLinearMap (F := F)
  map_add' g₁ g₂ := by
    ext x
    simp [Polynomial.IsQLinearized.evalLinearMap_apply]
  map_smul' c g := by
    ext x
    change (Polynomial.qLinearizedMap E (Nat.card F) (c • g)).eval x =
      c • (Polynomial.qLinearizedMap E (Nat.card F) g).eval x
    rw [← algebraMap_smul E c g, LinearMap.map_smul, smul_eq_C_mul, eval_mul, eval_C,
      Algebra.smul_def]

/-- Equivalence with Ore's $q$-linearized lift: every $F$-linear endomorphism $f : E \to_F E$ over
finite fields $E / F$ is uniquely given by evaluating `Polynomial.qLinearizedMap E (Nat.card F) g`
for a polynomial $g \in E[X]$ of degree strictly less than $[E : F]$. -/
theorem existsUnique_qLinearizedMap_eval_eq (f : E →ₗ[F] E) :
    ∃! g : E[X], g.degree < Module.finrank F E ∧
      ∀ x : E, f x = (Polynomial.qLinearizedMap E (Nat.card F) g).eval x := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  set n := Module.finrank F E
  let ψ : (Fin n → E) →ₗ[F] E[X] :=
    { toFun := fun a ↦ ∑ i : Fin n, monomial (i : ℕ) (a i)
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (smul_monomial (a := c) (b := a i) (n := (i : ℕ))).symm }
  let Φ : (Fin n → E) →ₗ[F] (E →ₗ[F] E) := evalQLinearizedHom.comp ψ
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro a ha
    let g := ∑ i : Fin n, monomial (i : ℕ) (a i)
    let P := Polynomial.qLinearizedMap E (Nat.card F) g
    have hP0 : P = 0 := by
      by_contra hne
      have hg0 : g ≠ 0 := fun h ↦ hne (by simp [P, h])
      have hg_lt : g.natDegree < n := by
        refine (natDegree_sum_le _ _).trans_lt ?_
        change (Finset.univ : Finset _).sup _ < _
        rw [Finset.sup_lt_iff Module.finrank_pos]; intro i _
        exact (natDegree_monomial_le (a i)).trans_lt i.isLt
      have hdeg : P.natDegree < Fintype.card E := by
        rw [Polynomial.natDegree_qLinearizedMap Finite.one_lt_card hg0,
          ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E)]
        exact Nat.pow_lt_pow_right Finite.one_lt_card hg_lt
      have hcard : Fintype.card E ≤ P.roots.card := by
        rw [← Finset.card_univ, Finset.card_def]
        exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr fun x _ ↦
          (mem_roots hne).mpr (congrArg (fun φ : E →ₗ[F] E ↦ φ x) ha))
      exact (hcard.trans (card_roots' P)).not_gt hdeg
    have hg0 : g = 0 := (Polynomial.qLinearizedMap_eq_zero_iff Finite.one_lt_card).mp hP0
    ext i
    have hc : Polynomial.lcoeff E (i : ℕ) g = 0 := by simp [Polynomial.lcoeff_apply, hg0]
    rw [show g = ∑ j : Fin n, monomial (j : ℕ) (a j) from rfl, map_sum,
      Finset.sum_eq_single i] at hc
    · simpa [Polynomial.lcoeff_apply] using hc
    · intro j _ hji; exact coeff_monomial_of_ne _ (fun h ↦ hji (Fin.ext h.symm))
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hfin : Module.finrank F (Fin n → E) = Module.finrank F (E →ₗ[F] E) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_linearMap]
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj⟩
  obtain ⟨a, ha⟩ := hΦ_bij.2 f
  let g₀ : E[X] := ∑ i : Fin n, monomial (i : ℕ) (a i)
  have hg₀_deg : g₀.degree < n := (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ ↦
      (degree_monomial_le (i : ℕ) (a i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt))
  refine ⟨g₀, ⟨hg₀_deg, fun x ↦ (congrArg (fun φ : E →ₗ[F] E ↦ φ x) ha).symm⟩,
    fun g ⟨hgd, hge⟩ ↦ ?_⟩
  have hg_sum : g = ∑ i : Fin n, monomial (i : ℕ) (g.coeff (i : ℕ)) := by
    ext m; change _ = Polynomial.lcoeff E m _; rw [map_sum]; simp only [Polynomial.lcoeff_apply]
    by_cases hm : m < n
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro j _ hjm; exact coeff_monomial_of_ne _ (fun h ↦ hjm (Fin.ext h.symm))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun j _ ↦ coeff_monomial_of_ne _ (by have := j.isLt; omega)]
      exact coeff_eq_zero_of_degree_lt
        (hgd.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))
  have ha_eq : (fun i : Fin n ↦ g.coeff (i : ℕ)) = a := hΦ_bij.1 <| by
    rw [ha]; ext x
    change (Polynomial.qLinearizedMap E (Nat.card F)
      (∑ i : Fin n, monomial (i : ℕ) (g.coeff (i : ℕ)))).eval x = f x
    rw [← hg_sum, hge x]
  rw [hg_sum]; exact Finset.sum_congr rfl fun i _ ↦ congrArg (monomial (i : ℕ)) (congrFun ha_eq i)

/-- Every $F$-linear endomorphism $f : E \to_F E$ of a finite field extension $E / F$ is uniquely
represented as a $|F|$-polynomial $\sum_{i < [E : F]} a_i x^{|F|^i}$ with coefficients in $E$. -/
theorem existsUnique_coeff_sum_pow_natCard (f : E →ₗ[F] E) :
    ∃! a : Fin (Module.finrank F E) → E,
      ∀ x : E, f x = ∑ i : Fin (Module.finrank F E), a i * x ^ (Nat.card F ^ (i : ℕ)) := by
  obtain ⟨g, ⟨hgd, hge⟩, hgu⟩ := existsUnique_qLinearizedMap_eval_eq f
  have heval : ∀ (c : Fin (Module.finrank F E) → E) (x : E),
      (Polynomial.qLinearizedMap E (Nat.card F)
        (∑ i : Fin (Module.finrank F E), monomial (i : ℕ) (c i))).eval x =
      ∑ i : Fin (Module.finrank F E), c i * x ^ (Nat.card F ^ (i : ℕ)) := fun c x ↦ by
    rw [map_sum]; change Polynomial.evalRingHom x _ = _; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [eval_monomial]
  have hg_sum : g = ∑ i : Fin (Module.finrank F E), monomial (i : ℕ) (g.coeff (i : ℕ)) := by
    ext m; change _ = Polynomial.lcoeff E m _; rw [map_sum]; simp only [Polynomial.lcoeff_apply]
    by_cases hm : m < Module.finrank F E
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro j _ hjm; exact coeff_monomial_of_ne _ (fun h ↦ hjm (Fin.ext h.symm))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun j _ ↦ coeff_monomial_of_ne _ (by have := j.isLt; omega)]
      exact coeff_eq_zero_of_degree_lt
        (hgd.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))
  refine ⟨fun i ↦ g.coeff (i : ℕ), fun x ↦ by rw [hge x, ← heval]; congr 2, fun b hb ↦ ?_⟩
  have hbg : (∑ i : Fin (Module.finrank F E), monomial (i : ℕ) (b i)) = g :=
    hgu _ ⟨(degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ ↦
        (degree_monomial_le (i : ℕ) (b i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)),
      fun x ↦ by rw [heval, hb x]⟩
  ext i
  have hc := congrArg (Polynomial.lcoeff E (i : ℕ)) hbg
  rw [map_sum, Finset.sum_eq_single i] at hc
  · simpa [Polynomial.lcoeff_apply] using hc
  · intro j _ hji; exact coeff_monomial_of_ne _ (fun h ↦ hji (Fin.ext h.symm))
  · intro hi; exact (hi (Finset.mem_univ i)).elim

end QPolynomialRepresentation

end LinearMap

/-! ### 3. Boundary Cases and Cardinality Modulo $|F|$ -/

namespace Projectivization

section BoundaryAndCongruence

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- A rank-$1$ $F$-linear set consists of a single projective point. -/
theorem ncard_linearSet_eq_one_of_finrank_eq_one {U : Submodule F V}
    (hU : Module.finrank F U = 1) :
    (linearSet E U).ncard = 1 := by
  have _ : Module.Finite F U := Module.finite_of_finrank_eq_succ hU
  have _ : Nontrivial U := Module.finrank_pos_iff.mp (hU ▸ zero_lt_one)
  obtain ⟨⟨u, huU⟩, hu0⟩ := exists_ne (0 : U)
  have hu0' : u ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have hspan : Submodule.span F {u} = U := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU))
    (by rw [hU, finrank_span_singleton hu0'])
  have hset : linearSet E U = {mk E u hu0'} := by
    ext P; simp only [mem_linearSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨v, hvU, hv0, hP⟩ ↦ ?_, fun hP ↦ ⟨u, huU, hu0', hP.symm⟩⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hvU)
    exact hP ▸ (mk_eq_mk_iff' E _ _ hv0 hu0').mpr ⟨algebraMap F E c, algebraMap_smul E c u⟩
  rw [hset, Set.ncard_singleton]

/-- Full-line boundary case: in a projective line $\mathbb{P}_E(V)$ ($\dim_E V = 2$) over finite
fields $E / F$, any $F$-subspace $U \le V$ with $\dim_F U > [E : F]$ determines the whole line. -/
theorem linearSet_eq_univ_of_finrank_gt [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F E < Module.finrank F U) :
    linearSet E U = Set.univ := by
  by_contra hne
  have hle := (linearSet_ne_univ_iff_finrank_le (by omega) U).mp hne; rw [hV] at hle; omega

/-- Cardinality in the full-line boundary case $\dim_E V = 2$ and $\dim_F U > [E : F]$. -/
theorem ncard_linearSet_eq_pow_add_one_of_finrank_gt [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V}
    (hU : Module.finrank F E < Module.finrank F U) :
    (linearSet E U).ncard = Nat.card F ^ Module.finrank F E + 1 := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [linearSet_eq_univ_of_finrank_gt hV hU, ncard_univ_eq_qSum, hV,
    qSum_succ, qSum_one, pow_one, add_comm, Module.natCard_eq_pow_finrank (K := F) (V := E)]

/-- Every nonempty finite $F$-linear set has cardinality congruent to $1$ modulo $|F|$. -/
theorem card_dvd_ncard_linearSet_sub_one [Finite E] [FiniteDimensional E V]
    {U : Submodule F V} (hU : 1 ≤ Module.finrank F U) :
    Nat.card F ∣ ((linearSet E U).ncard - 1) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have _ : Finite V := Module.finite_of_finite E
  let _ : Fintype (linearSet E U) := Fintype.ofFinite (linearSet E U)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hUbot : U ≠ ⊥ := fun h ↦ by
    have : Module.finrank F U = 0 := h ▸ finrank_bot F V; omega
  have hpos : 1 ≤ (linearSet E U).toFinset.card := by
    obtain ⟨P, hP⟩ := Set.ne_empty_iff_nonempty.mp
      (mt (linearSet_eq_empty_iff (E := E)).mp hUbot)
    exact Finset.card_pos.mpr ⟨P, Set.mem_toFinset.mpr hP⟩
  have hadd : (Nat.card F ^ Module.finrank F U - 1) + (linearSet E U).toFinset.card =
      ∑ P ∈ (linearSet E U).toFinset, Nat.card F ^ linearSetWeight E U P := by
    rw [← sum_pow_linearSetWeight_sub_one (E := E) U]
    have h1 : (linearSet E U).toFinset.card =
        ∑ _P ∈ (linearSet E U).toFinset, (1 : ℕ) := by simp
    conv_lhs => rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have hdvd_sum : Nat.card F ∣
      ∑ P ∈ (linearSet E U).toFinset, Nat.card F ^ linearSetWeight E U P :=
    Finset.dvd_sum fun P hP ↦ dvd_pow_self (Nat.card F) <| by
      have hw := (linearSetWeight_pos_iff_mem_linearSet U P).mpr (Set.mem_toFinset.mp hP); omega
  have heq : Nat.card F ^ Module.finrank F U + ((linearSet E U).toFinset.card - 1) =
      ∑ P ∈ (linearSet E U).toFinset, Nat.card F ^ linearSetWeight E U P := by
    have : 1 ≤ Nat.card F ^ Module.finrank F U := Nat.one_le_pow _ _ (by omega); omega
  rw [Set.ncard_eq_toFinset_card' (linearSet E U)]
  exact (Nat.dvd_add_right (dvd_pow_self _ (by omega))).mp (heq ▸ hdvd_sum)

end BoundaryAndCongruence

/-! ### 4. De Beule–Van de Voorde Minimum Size Theorem -/

section DeBeuleVanDeVoorde

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

private lemma subspacePolynomial_dvd_X_pow_card_sub_X [Finite F] [Finite E]
    (W : Submodule F E) [Module.Finite F W] :
    W.subspacePolynomial ∣ (X ^ Nat.card E - X : E[X]) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E; let _ : Fintype W := Fintype.ofFinite W
  have hG_mon : (X ^ Fintype.card E - X : E[X]).Monic := (monic_X_pow _).sub_of_left <| by
    rw [degree_X, degree_X_pow]; exact_mod_cast Fintype.one_lt_card (α := E)
  rw [Nat.card_eq_fintype_card, Submodule.subspacePolynomial_eq_prod]
  let s : Finset E := Finset.univ.filter (· ∈ W)
  have heq : (∏ w : W, (X - C (w : E) : E[X])) = (s.val.map fun x : E ↦ X - C x).prod := by
    rw [Finset.prod_eq_multiset_prod]
    exact Finset.prod_bij (fun w _ ↦ (w : E))
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [heq, Multiset.prod_X_sub_C_dvd_iff_le_roots hG_mon.ne_zero,
    Multiset.le_iff_subset (Finset.nodup _)]
  intro x _; rw [mem_roots hG_mon.ne_zero, IsRoot.def]; simp [FiniteField.pow_card]

private lemma prod_X_sub_linearMap_eq_pow_subspacePolynomial [Finite F] [Finite E]
    {S : Submodule F E} [Fintype S] (φ : S →ₗ[F] E) [Module.Finite F (LinearMap.range φ)] :
    (∏ x : S, (X - C (φ x) : E[X])) =
      (LinearMap.range φ).subspacePolynomial ^
        (Nat.card F ^ Module.finrank F (LinearMap.ker φ)) := by
  classical
  have _ : Module.Finite F (LinearMap.ker φ) := Module.Finite.of_finite
  let _ : Fintype (LinearMap.range φ) := Fintype.ofFinite _
  let _ : Fintype (LinearMap.ker φ) := Fintype.ofFinite _
  rw [Submodule.subspacePolynomial_eq_prod, ← Finset.prod_pow,
    ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (LinearMap.range φ)))
      (g := fun x : S ↦ (⟨φ x, ⟨x, rfl⟩⟩ : LinearMap.range φ))
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun z _ ↦ ?_; obtain ⟨x₀, hx₀⟩ := z.property
  rw [Finset.prod_congr rfl fun x hx ↦ by
        rw [show φ x = (z : E) from congrArg Subtype.val (Finset.mem_filter.mp hx).2],
    Finset.prod_const]; congr 1
  have hcard : (Finset.univ.filter
      (fun x : S ↦ (⟨φ x, ⟨x, rfl⟩⟩ : LinearMap.range φ) = z)).card =
      Fintype.card (LinearMap.ker φ) := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun x hx ↦ (⟨x - x₀, by
        rw [LinearMap.mem_ker, map_sub, hx₀, sub_eq_zero]
        exact congrArg Subtype.val (Finset.mem_filter.mp hx).2⟩ : LinearMap.ker φ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ sub_left_inj.mp (congrArg (Subtype.val : LinearMap.ker φ → S) h))
      fun k _ ↦ ⟨x₀ + k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
        simp [map_add, hx₀, LinearMap.mem_ker.mp k.property]⟩, Subtype.ext (by simp)⟩
  rw [hcard, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F)]

private lemma prod_X_add_C_spec {α : Type*} (s : Finset α) (p : α → E[X])
    (hp : ∀ a ∈ s, (p a).natDegree ≤ 1) :
    let P : (E[X])[X] := ∏ a ∈ s, (X + C (p a))
    P.Monic ∧ P.natDegree = s.card ∧ ∀ j, (P.coeff j).natDegree ≤ s.card - j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, fun j ↦ ?_⟩
    rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | @insert a s ha ih =>
    obtain ⟨hmon, hdeg, hcoeff⟩ := ih fun b hb ↦ hp b (Finset.mem_insert_of_mem hb)
    have hpa : (p a).natDegree ≤ 1 := hp a (Finset.mem_insert_self a s)
    set Q : (E[X])[X] := ∏ b ∈ s, (X + C (p b))
    have hprod : (∏ b ∈ insert a s, (X + C (p b))) = (X + C (p a)) * Q := Finset.prod_insert ha
    refine ⟨by rw [hprod]; exact (monic_X_add_C _).mul hmon, ?_, fun j ↦ ?_⟩
    · rw [hprod, (monic_X_add_C _).natDegree_mul hmon, natDegree_X_add_C, hdeg,
        Finset.card_insert_of_notMem ha]; omega
    · rw [hprod, Finset.card_insert_of_notMem ha, add_mul, coeff_add, coeff_C_mul]
      cases j with
      | zero =>
        simp only [coeff_X_mul_zero, zero_add, Nat.sub_zero]
        have h1 := natDegree_mul_le (p := p a) (q := Q.coeff 0); have h2 := hcoeff 0; omega
      | succ j =>
        rw [coeff_X_mul]
        refine (natDegree_add_le _ _).trans (max_le (by have := hcoeff j; omega) ?_)
        by_cases hQ : Q.coeff (j + 1) = 0
        · simp [hQ]
        · have hj : j + 1 ≤ s.card := hdeg ▸ le_natDegree_of_ne_zero hQ
          have h1 := natDegree_mul_le (p := p a) (q := Q.coeff (j + 1))
          have h2 := hcoeff (j + 1); omega

private lemma modByMonic_coeff_natDegree_le {H : (E[X])[X]} (hH_mon : H.Monic)
    (hH_bound : ∀ j, (H.coeff j).natDegree ≤ H.natDegree - j)
    {M : ℕ} (A : (E[X])[X]) (hA_deg : A.natDegree ≤ M)
    (hA_bound : ∀ j, (A.coeff j).natDegree ≤ M - j) :
    ∀ j, ((A %ₘ H).coeff j).natDegree ≤ M - j := by
  set d := H.natDegree
  suffices ∀ m (P : (E[X])[X]), P.natDegree = m → P.natDegree ≤ M →
      (∀ j, (P.coeff j).natDegree ≤ M - j) →
      ∀ j, ((P %ₘ H).coeff j).natDegree ≤ M - j from
    this A.natDegree A rfl hA_deg hA_bound
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
  intro P hPm hPM hPb j
  by_cases hlt : m < d
  · have hlt' : P.degree < H.degree := by
      rw [degree_eq_natDegree hH_mon.ne_zero]
      by_cases hP0 : P = 0
      · subst hP0; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hP0, hPm]; exact WithBot.coe_lt_coe.mpr hlt
    rw [(modByMonic_eq_self_iff hH_mon).mpr hlt']; exact hPb j
  · by_cases hd0 : d = 0
    · simp [Polynomial.eq_one_of_monic_natDegree_zero hH_mon hd0]
    · let a := P.leadingCoeff; let step := C a * X ^ (m - d) * H; let P' := P - step
      have hstep : ∀ i, step.coeff i = if m - d ≤ i then a * H.coeff (i - (m - d)) else 0 :=
        fun i ↦ by
          rw [show step = X ^ (m - d) * (C a * H) by ring, coeff_X_pow_mul']
          split_ifs <;> simp [coeff_C_mul]
      have hP'_lt : P'.natDegree < m := by
        have hle : P'.natDegree ≤ m - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
          rw [coeff_sub, hstep]
          by_cases him : i = m
          · subst him
            rw [ite_eq_left (by omega : i - d ≤ i), show i - (i - d) = d by omega,
              show H.coeff d = 1 from hH_mon.coeff_natDegree, mul_one,
              show a = P.coeff i by rw [← hPm]; rfl, sub_self]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
              ite_eq_left (by omega : m - d ≤ i),
              coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < i - (m - d)),
              mul_zero, sub_self]
        omega
      have hP'_bound : ∀ i, (P'.coeff i).natDegree ≤ M - i := fun i ↦ by
        rw [coeff_sub]; refine (natDegree_sub_le _ _).trans (max_le (hPb i) ?_)
        rw [hstep]; split_ifs with hi
        · by_cases hH0 : H.coeff (i - (m - d)) = 0
          · simp [hH0]
          · have hi_le : i - (m - d) ≤ d := le_natDegree_of_ne_zero hH0
            have ha_deg : a.natDegree ≤ M - m := by
              have := hPb m; rwa [show a = P.coeff m by rw [← hPm]; rfl]
            have h1 := natDegree_mul_le (p := a) (q := H.coeff (i - (m - d)))
            have h2 := hH_bound (i - (m - d)); omega
        · simp
      have hmod_eq : P %ₘ H = P' %ₘ H := by
        have hP_eq : P = P' + (C a * X ^ (m - d)) * H := by simp only [P', step]; ring
        rw [hP_eq, add_modByMonic,
          (modByMonic_eq_zero_iff_dvd hH_mon).mpr (dvd_mul_left H _), add_zero]
      rw [hmod_eq]; exact ih P'.natDegree hP'_lt P' rfl (hP'_lt.le.trans (hPm ▸ hPM)) hP'_bound j

private lemma exists_C_prod_mul_eq_of_map_eval_eq_zero [Fintype E] [DecidableEq E]
    (R : (E[X])[X]) (D : Finset E) (hR_deg : R.natDegree ≤ Fintype.card E)
    (hR_bound : ∀ j, (R.coeff j).natDegree ≤ Fintype.card E - j)
    (hzero : ∀ y : E, y ∉ D → R.map (Polynomial.evalRingHom y) = 0) :
    ∃ G : (E[X])[X],
      R = C (∏ y ∈ (Finset.univ \ D), (X - C y)) * G ∧ G.natDegree ≤ D.card := by
  let Fpoly : E[X] := ∏ y ∈ (Finset.univ \ D), (X - C y)
  have hF_mon : Fpoly.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hF_deg : Fpoly.natDegree = Fintype.card E - D.card := by
    have h := natDegree_prod_of_monic (Finset.univ \ D) (fun y : E ↦ X - C y)
      fun _ _ ↦ monic_X_sub_C _
    simp [Fpoly, h, Finset.card_sdiff]
  have hF_dvd : ∀ j, Fpoly ∣ R.coeff j := fun j ↦ by
    by_cases hRj : R.coeff j = 0
    · rw [hRj]; exact dvd_zero _
    · rw [show Fpoly = ((Finset.univ \ D).val.map fun y : E ↦ X - C y).prod from
        (Finset.prod_eq_multiset_prod _ _).symm,
        Multiset.prod_X_sub_C_dvd_iff_le_roots hRj, Multiset.le_iff_subset (Finset.nodup _)]
      intro y hy; rw [mem_roots hRj, IsRoot.def]
      have h := congrArg (fun P : E[X] ↦ P.coeff j) (hzero y (Finset.mem_sdiff.mp hy).2)
      rwa [coeff_map, coe_evalRingHom] at h
  let G : (E[X])[X] := ∑ j ∈ R.support, monomial j (R.coeff j /ₘ Fpoly)
  have hG_coeff : ∀ j, G.coeff j = R.coeff j /ₘ Fpoly := fun j ↦ by
    change Polynomial.lcoeff E[X] j G = _
    rw [show G = ∑ i ∈ R.support, monomial i (R.coeff i /ₘ Fpoly) from rfl, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hj : j ∈ R.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; exact coeff_monomial_of_ne _ hij.symm
      · intro h; exact (h hj).elim
    · rw [Finset.sum_eq_zero fun i hi ↦ coeff_monomial_of_ne _ (by rintro rfl; exact hj hi),
        notMem_support_iff.mp hj, zero_divByMonic]
  have hR_eq : R = C Fpoly * G := by
    ext j : 2; rw [coeff_C_mul, hG_coeff]
    have hadd := modByMonic_add_div (R.coeff j) Fpoly
    rw [(modByMonic_eq_zero_iff_dvd hF_mon).mpr (hF_dvd j), zero_add] at hadd; exact hadd.symm
  refine ⟨G, hR_eq, natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_⟩
  by_contra hGj0
  have hRj_eq : R.coeff j = Fpoly * G.coeff j := by
    simpa [coeff_C_mul] using congrArg (fun P : (E[X])[X] ↦ P.coeff j) hR_eq
  have hRj0 : R.coeff j ≠ 0 := hRj_eq ▸ mul_ne_zero hF_mon.ne_zero hGj0
  have hj_le : j ≤ Fintype.card E := (le_natDegree_of_ne_zero hRj0).trans hR_deg
  have hD_le : D.card ≤ Fintype.card E := Finset.card_le_univ D
  have hnat : (R.coeff j).natDegree = Fpoly.natDegree + (G.coeff j).natDegree := by
    rw [hRj_eq, natDegree_mul hF_mon.ne_zero hGj0]
  have hbd := hR_bound j; omega

/-- Algebraic Rédei-polynomial core: given a $k$-dimensional $F$-subspace $S \le E$
($2 \le k \le n$) and $f : S \to_F E$ with $\dim_F \ker f = 1$, the direction set $D$ has size
at least $|F|^{k - 1}$. -/
private lemma pow_sub_one_le_card_directions_of_ker_one [Finite F] [Finite E]
    (S : Submodule F E) [Module.Finite F S] (f : S →ₗ[F] E)
    (hk2 : 2 ≤ Module.finrank F S) (hkn : Module.finrank F S ≤ Module.finrank F E)
    (hker : Module.finrank F (LinearMap.ker f) = 1) (D : Finset E) (hD_zero : (0 : E) ∈ D)
    (hD_ker : ∀ y : E, y ∉ D → LinearMap.ker (f - y • S.subtype) = ⊥) :
    Nat.card F ^ (Module.finrank F S - 1) ≤ D.card := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let _ : Fintype E := Fintype.ofFinite E; let _ : Fintype S := Fintype.ofFinite S
  set q := Nat.card F; set n := Module.finrank F E; set k := Module.finrank F S
  have hq : 1 < q := Finite.one_lt_card
  have hcardE : Fintype.card E = q ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E)]
  have hcardS : Fintype.card S = q ^ k := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := S)]
  have hrange_dim : Module.finrank F (LinearMap.range f) = k - 1 := by
    have := LinearMap.finrank_range_add_finrank_ker f; rw [hker] at this; omega
  let H : (E[X])[X] := ∏ x : S, (X + C (C (x : E) * X - C (f x)))
  obtain ⟨hH_mon, hH_deg, hH_bound⟩ := prod_X_add_C_spec Finset.univ
    (fun x : S ↦ (C (x : E) * X - C (f x) : E[X])) fun _ _ ↦
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  rw [Finset.card_univ, hcardS] at hH_deg hH_bound
  let ev : E → (E[X])[X] →+* E[X] := fun y ↦ Polynomial.mapRingHom (Polynomial.evalRingHom y)
  have hev_H : ∀ y : E, ev y H =
      (LinearMap.range (f - y • S.subtype)).subspacePolynomial ^
        (q ^ Module.finrank F (LinearMap.ker (f - y • S.subtype))) := fun y ↦ by
    have _ : Module.Finite F (LinearMap.range (f - y • S.subtype)) := Module.Finite.of_finite
    have hmap : ev y H = ∏ x : S, (X - C ((f - y • S.subtype) x)) := by
      change H.map (Polynomial.evalRingHom y) = _; rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      change X + C ((C (x : E) * X - C (f x)).eval y) = _
      simp only [eval_sub, eval_mul, eval_C, eval_X, LinearMap.sub_apply, LinearMap.smul_apply,
        Submodule.coe_subtype, smul_eq_mul]
      rw [show (x : E) * y - f x = -(f x - y * (x : E)) by ring, map_neg]; ring
    rw [hmap]; exact prod_X_sub_linearMap_eq_pow_subspacePolynomial (f - y • S.subtype)
  let A : (E[X])[X] := X ^ (q ^ n) - X; let Q := A /ₘ H; let R := A %ₘ H
  have hqn_gt1 : 1 < q ^ n := one_lt_pow₀ hq (by have : 0 < n := Module.finrank_pos; omega)
  have hR_bound : ∀ j, (R.coeff j).natDegree ≤ q ^ n - j :=
    modByMonic_coeff_natDegree_le hH_mon (fun j ↦ hH_deg ▸ hH_bound j) A
      ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp; omega)))
      fun j ↦ by simp only [A, coeff_sub, coeff_X_pow, coeff_X]; split_ifs <;> simp
  have hR_lt_qk : R.natDegree < q ^ k := by
    by_cases hR0 : R = 0
    · rw [hR0, natDegree_zero]; exact pow_pos (by omega) _
    · rw [← hH_deg]; exact natDegree_lt_natDegree hR0 (degree_modByMonic_lt A hH_mon)
  have hdiv_eq : Q * H + R = A := by rw [mul_comm, add_comm]; exact modByMonic_add_div A H
  have hev_R_zero : ∀ y : E, y ∉ D → R.map (Polynomial.evalRingHom y) = 0 := fun y hy ↦ by
    have hker0 := hD_ker y hy
    have _ : Module.Finite F (LinearMap.range (f - y • S.subtype)) := Module.Finite.of_finite
    have hevH_y : ev y H = (LinearMap.range (f - y • S.subtype)).subspacePolynomial := by
      rw [hev_H y, hker0, finrank_bot, pow_zero, pow_one]
    have hdvd_A : ev y H ∣ ev y A := by
      rw [hevH_y, show ev y A = X ^ Nat.card E - X by
        change A.map (Polynomial.evalRingHom y) = _; simp [A, Nat.card_eq_fintype_card, hcardE]]
      exact subspacePolynomial_dvd_X_pow_card_sub_X _
    have hdvd_R : ev y H ∣ ev y R := by
      have heq : ev y Q * ev y H + ev y R = ev y A := by
        simpa [map_add, map_mul] using congrArg (ev y) hdiv_eq
      rw [eq_sub_of_add_eq' heq]; exact dvd_sub hdvd_A (dvd_mul_left _ _)
    have hH_deg_y : (ev y H).natDegree = q ^ k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (f - y • S.subtype)
      rw [hker0, finrank_bot, add_zero] at hrn
      rw [hevH_y, Submodule.natDegree_subspacePolynomial, hrn]
    by_contra hRne
    exact (natDegree_le_of_dvd hdvd_R hRne).not_gt
      (hH_deg_y.symm ▸ natDegree_map_le.trans_lt hR_lt_qk)
  obtain ⟨G, hR_eq_FG, hG_deg⟩ := exists_C_prod_mul_eq_of_map_eval_eq_zero R D
    (hcardE.symm ▸ hR_lt_qk.le.trans (Nat.pow_le_pow_right (by omega) hkn))
    (fun j ↦ hcardE.symm ▸ hR_bound j) hev_R_zero
  set Fpoly : E[X] := ∏ y ∈ (Finset.univ \ D), (X - C y)
  have hF0_ne : Fpoly.eval 0 ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]; intro y hy
    have hy0 : y ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hD_zero)
    simpa [eval_sub, eval_X, eval_C] using hy0
  have hevH_0 : ev 0 H = (LinearMap.range f).subspacePolynomial ^ q := by
    have h0 := hev_H 0
    rw [show f - (0 : E) • S.subtype = f by simp, hker, pow_one] at h0; exact h0
  have hev0_eq : ev 0 Q * ev 0 H + C (Fpoly.eval 0) * ev 0 G = X ^ (q ^ n) - X := by
    have h := congrArg (ev 0) (hR_eq_FG ▸ hdiv_eq); rw [map_add, map_mul, map_mul] at h
    have hC : ev 0 (C Fpoly) = C (Fpoly.eval 0) := by
      change (C Fpoly).map (Polynomial.evalRingHom 0) = _; rw [Polynomial.map_C]; rfl
    have hA : ev 0 A = X ^ (q ^ n) - X := by
      change A.map (Polynomial.evalRingHom 0) = _; simp [A]
    rwa [hC, hA] at h
  have _ : Module.Finite F (LinearMap.range f) := Module.Finite.of_finite
  have hdvd_G0 : (LinearMap.range f).subspacePolynomial ∣ ev 0 G := by
    have hdvd_A0 : (LinearMap.range f).subspacePolynomial ∣ (X ^ (q ^ n) - X : E[X]) := by
      have := subspacePolynomial_dvd_X_pow_card_sub_X (LinearMap.range f)
      rwa [Nat.card_eq_fintype_card, hcardE] at this
    obtain ⟨T, hT⟩ : (LinearMap.range f).subspacePolynomial ∣ C (Fpoly.eval 0) * ev 0 G := by
      rw [eq_sub_of_add_eq' hev0_eq]
      exact dvd_sub hdvd_A0 (dvd_mul_of_dvd_right (hevH_0.symm ▸ dvd_pow_self _ (by omega)) _)
    refine ⟨C (Fpoly.eval 0)⁻¹ * T, ?_⟩
    calc ev 0 G = C (Fpoly.eval 0)⁻¹ * (C (Fpoly.eval 0) * ev 0 G) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hF0_ne, map_one, one_mul]
      _ = (LinearMap.range f).subspacePolynomial * (C (Fpoly.eval 0)⁻¹ * T) := by rw [hT]; ring
  have hevG0_ne : ev 0 G ≠ 0 := by
    intro hG0
    have hX_dvd : (X : E[X]) ∣ (LinearMap.range f).subspacePolynomial := by
      rw [← sub_zero (X : E[X]), ← C_0, dvd_iff_isRoot, IsRoot.def,
        Submodule.eval_subspacePolynomial_eq_zero_iff]; exact zero_mem _
    obtain ⟨W, hW⟩ := dvd_mul_of_dvd_right
      (hevH_0.symm ▸ (pow_dvd_pow X (by omega : 2 ≤ q)).trans (pow_dvd_pow_of_dvd hX_dvd q))
      (ev 0 Q)
    have hcoeff1 := congrArg (fun P : E[X] ↦ P.coeff 1) hev0_eq
    rw [hG0, mul_zero, add_zero, hW, coeff_X_pow_mul'] at hcoeff1
    have hrhs : (X ^ (q ^ n) - X : E[X]).coeff 1 = -1 := by
      rw [coeff_sub, coeff_X_pow, coeff_X, ite_eq_right (by omega), ite_eq_left rfl, zero_sub]
    rw [ite_eq_right (by omega), hrhs] at hcoeff1
    exact neg_ne_zero.mpr one_ne_zero hcoeff1.symm
  calc q ^ (k - 1) = (LinearMap.range f).subspacePolynomial.natDegree := by
        rw [Submodule.natDegree_subspacePolynomial, hrange_dim]
    _ ≤ (ev 0 G).natDegree := natDegree_le_of_dvd hdvd_G0 hevG0_ne
    _ ≤ G.natDegree := natDegree_map_le
    _ ≤ D.card := hG_deg

private lemma pow_add_one_le_ncard_linearSet_coord [Finite E] (U : Submodule F (E × E))
    (hk2 : 2 ≤ Module.finrank F U) (hkn : Module.finrank F U ≤ Module.finrank F E)
    (hinf : mk E ((0 : E), (1 : E)) (by simp) ∉ linearSet E U)
    (hw0 : linearSetWeight E U (mk E ((1 : E), (0 : E)) (by simp)) = 1) :
    Nat.card F ^ (Module.finrank F U - 1) + 1 ≤ (linearSet E U).ncard := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let _ : Fintype E := Fintype.ofFinite E
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨S, eS, f, _, hf_mem, hp_eq⟩ := exists_fst_subtype_graph hinf
  have _ : Module.Finite F S := Module.Finite.of_finite
  have hdimS : Module.finrank F S = Module.finrank F U := eS.finrank_eq.symm
  have hker_dim : Module.finrank F (LinearMap.ker f) = 1 := by
    rw [← hw0, linearSetWeight_mk]
    let ek : LinearMap.ker f ≃ₗ[F] ↥(((E ∙ ((1 : E), (0 : E))).restrictScalars F) ⊓ U) :=
      { toFun := fun x ↦ ⟨((x.val : E), (0 : E)), ⟨by
          change ((x.val : E), (0 : E)) ∈ E ∙ ((1 : E), (0 : E))
          rw [Submodule.mem_span_singleton]; exact ⟨(x.val : E), by simp⟩,
          (LinearMap.mem_ker.mp x.property) ▸ hf_mem x.val⟩⟩
        invFun := fun p ↦ ⟨eS ⟨p.val, p.property.2⟩, by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p.property.1
          have h2 : p.val.2 = 0 := by simpa using (congrArg Prod.snd hc).symm
          rw [LinearMap.mem_ker]
          exact (congrArg Prod.snd (hp_eq ⟨p.val, p.property.2⟩).2).trans h2⟩
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun c _ ↦ Subtype.ext (Prod.ext rfl (smul_zero c).symm)
        left_inv := fun x ↦ Subtype.ext <| by
          have hpair := (hp_eq ⟨((x.val : E), (0 : E)),
            (LinearMap.mem_ker.mp x.property) ▸ hf_mem x.val⟩).2
          exact Subtype.ext (congrArg Prod.fst hpair)
        right_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.1
          have hb : b = 0 := by simpa using (congrArg Prod.snd hc).symm
          have hfst := congrArg Prod.fst (hp_eq ⟨(a, b), h.2⟩).2
          exact Subtype.ext (Prod.ext hfst hb.symm) }
    exact ek.finrank_eq
  let D : Finset E := Finset.univ.filter fun y : E ↦ mk E ((1 : E), y) (by simp) ∈ linearSet E U
  have hN_eq : D.card = (linearSet E U).ncard := by
    have himg : (fun y : E ↦ mk E ((1 : E), y) (by simp)) '' (D : Set E) = linearSet E U := by
      ext P; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, D]
      refine ⟨fun ⟨y, hy, hP⟩ ↦ hP ▸ hy, fun hP ↦ ?_⟩
      obtain ⟨y, hy⟩ := exists_mk_one_eq_of_ne_zero_one (fun h ↦ hinf (h ▸ hP))
      exact ⟨y, hy.symm ▸ hP, hy⟩
    rw [← himg, Set.ncard_image_of_injective _ mk_one_injective, Set.ncard_coe_finset]
  have h0_mem : (0 : E) ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ 0, (linearSetWeight_pos_iff_mem_linearSet U _).mp (by omega)⟩
  have hD_ker : ∀ y : E, y ∉ D → LinearMap.ker (f - y • S.subtype) = ⊥ := fun y hy ↦ by
    rw [Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      smul_eq_mul, sub_eq_zero] at hx
    by_contra hx0
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (mk_mem_linearSet_iff (by simp)).mpr
      ⟨(x : E), fun h ↦ hx0 (Subtype.ext h), by
        rw [show (x : E) • ((1 : E), y) = ((x : E), f x) from
          Prod.ext (by simp) (by simp [hx, mul_comm])]; exact hf_mem x⟩⟩)
  have hle_D := hdimS ▸ pow_sub_one_le_card_directions_of_ker_one S f
    (hdimS ▸ hk2) (hdimS ▸ hkn) hker_dim D h0_mem hD_ker
  have hdvd_N : Nat.card F ∣ ((linearSet E U).ncard - 1) :=
    card_dvd_ncard_linearSet_sub_one (by omega)
  rw [← hN_eq] at hdvd_N ⊢; by_contra hlt
  have heq : D.card = Nat.card F ^ (Module.finrank F U - 1) := by omega
  have hdvd_one : Nat.card F ∣ 1 := by
    have hsub := Nat.dvd_sub (dvd_pow_self (Nat.card F) (by omega : Module.finrank F U - 1 ≠ 0))
      (heq ▸ hdvd_N)
    rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ (by omega))] at hsub
  exact (Nat.le_of_dvd zero_lt_one hdvd_one).not_gt hq

private lemma pow_add_one_le_ncard_linearSet_line [Finite E] [FiniteDimensional E V]
    (hV : Module.finrank E V = 2) {U : Submodule F V} (hk2 : 2 ≤ Module.finrank F U)
    (hP : ∃ P ∈ linearSet E U, linearSetWeight E U P = 1) :
    Nat.card F ^ (Module.finrank F U - 1) + 1 ≤ (linearSet E U).ncard := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  obtain ⟨P, hPU, hwP⟩ := hP
  by_cases hkn : Module.finrank F U ≤ Module.finrank F E
  · have hne_univ : linearSet E U ≠ Set.univ :=
      (linearSet_ne_univ_iff_finrank_le (by omega) U).mpr (by rw [hV]; simpa using hkn)
    obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ℙ E V, P₀ ∉ linearSet E U := by
      by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    have hne : P ≠ P₀ := fun h ↦ hP₀ (h ▸ hPU)
    let e := lineCoordEquiv hV hne; obtain ⟨he0, he1⟩ := mapEquiv_lineCoordEquiv_pair hV hne
    let U' : Submodule F (E × E) := U.map (e.restrictScalars F).toLinearMap
    have hdimU' : Module.finrank F U' = Module.finrank F U :=
      LinearEquiv.finrank_map_eq (e.restrictScalars F) U
    have hcardU' : (linearSet E U').ncard = (linearSet E U).ncard := by
      rw [← linearSet_map_linearEquiv e U, Set.ncard_image_of_injective _ (mapEquiv e).injective]
    have hinf : mk E ((0 : E), (1 : E)) (by simp) ∉ linearSet E U' := by
      rw [← linearSet_map_linearEquiv, ← he0]
      exact fun h ↦ hP₀ ((mapEquiv e).injective.mem_set_image.mp h)
    have hw0 : linearSetWeight E U' (mk E ((1 : E), (0 : E)) (by simp)) = 1 := by
      rw [← he1, linearSetWeight_map_linearEquiv, hwP]
    rw [← hdimU', ← hcardU']
    exact pow_add_one_le_ncard_linearSet_coord U' (hdimU' ▸ hk2) (hdimU' ▸ hkn) hinf hw0
  · have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (P.submodule.restrictScalars F) U
    have hdimP : Module.finrank F ↥(P.submodule.restrictScalars F) = Module.finrank F E := by
      have h1 := Module.finrank_mul_finrank F E P.submodule
      rw [P.finrank_submodule, mul_one] at h1; exact h1.symm
    have hsup : Module.finrank F ↥((P.submodule.restrictScalars F) ⊔ U) ≤
        2 * Module.finrank F E := by
      have hV' : Module.finrank F V = 2 * Module.finrank F E := by
        rw [← Module.finrank_mul_finrank F E V, hV, mul_comm]
      exact hV' ▸ Submodule.finrank_le _
    rw [hdimP, ← linearSetWeight_def, hwP] at hgrass
    have hUeq : Module.finrank F U = Module.finrank F E + 1 := by omega
    rw [ncard_linearSet_eq_pow_add_one_of_finrank_gt hV (by omega), hUeq, Nat.add_sub_cancel]

private lemma card_filter_notMem_subspace [Finite V]
    (W A : Submodule F V) [Fintype W] [DecidablePred fun w : W ↦ w.val ∉ A] (hAW : A ≤ W) :
    (Finset.univ.filter fun w : W ↦ w.val ∉ A).card =
      Nat.card F ^ Module.finrank F W - Nat.card F ^ Module.finrank F A := by
  classical
  have _ : Module.Finite F W := Module.Finite.of_finite
  have _ : Module.Finite F A := Module.Finite.of_finite
  let _ : Fintype A := Fintype.ofFinite A
  have hcomp : (Finset.univ.filter fun w : W ↦ w.val ∈ A).card = Fintype.card A := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun w hw ↦ (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : A))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : A → V) h))
      fun a _ ↦ ⟨⟨a.val, hAW a.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩,
          rfl⟩
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
    (p := fun w : W ↦ w.val ∈ A)
  rw [hcomp, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F) (V := W),
    Module.natCard_eq_pow_finrank (K := F) (V := A)] at htot
  convert (show (Finset.univ.filter fun w : W ↦ ¬ w.val ∈ A).card =
      Nat.card F ^ Module.finrank F W - Nat.card F ^ Module.finrank F A by omega)

/-- **Pencil counting identity (difference form)**: for any $F$-subspace $U \le V$ and any point
$P \in \mathbb{P}_E(V)$ of weight $1$,
$\sum_{L \in \mathrm{linePencil}(P)} (|F|^{\dim_F(L \cap U)} - |F|) = |F|^{\dim_F U} - |F|$. -/
theorem sum_pow_finrank_inter_linePencil_sub [Finite E] [FiniteDimensional E V]
    {U : Submodule F V} {P : ℙ E V} [Fintype (linePencil P)]
    (hwP : linearSetWeight E U P = 1) :
    ∑ L ∈ (linePencil P).toFinset,
        (Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) - Nat.card F) =
      Nat.card F ^ Module.finrank F U - Nat.card F := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have _ : Finite V := Module.finite_of_finite E; let _ : Fintype U := Fintype.ofFinite U
  let PU : Submodule F V := (P.submodule.restrictScalars F) ⊓ U
  have hdimPU : Module.finrank F PU = 1 := hwP
  let T : Finset U := Finset.univ.filter fun u : U ↦ u.val ∉ PU
  have hT_card : T.card = Nat.card F ^ Module.finrank F U - Nat.card F := by
    rw [card_filter_notMem_subspace U PU inf_le_right, hdimPU, pow_one]
  let φ : U → Subspace E V := fun u ↦ if h : u.val = 0 then ⊥ else joinLine P (mk E u.val h)
  have hφ_mem : ∀ u ∈ T, φ u ∈ (linePencil P).toFinset := fun u hu ↦ by
    have huP : u.val ∉ P.submodule := fun h ↦ (Finset.mem_filter.mp hu).2 ⟨h, u.property⟩
    have hu0 : u.val ≠ 0 := fun h ↦ huP (h ▸ zero_mem _)
    have hne : mk E u.val hu0 ≠ P := fun h ↦
      huP (by rw [← h, submodule_mk]; exact Submodule.mem_span_singleton_self u.val)
    rw [Set.mem_toFinset]; change (if h : u.val = 0 then ⊥ else joinLine P (mk E u.val h)) ∈ _
    rw [dite_eq_right (fun h ↦ (hu0 h).elim)]; exact joinLine_mem_linePencil hne
  rw [← hT_card, Finset.card_eq_sum_card_fiberwise hφ_mem]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hLp : L ∈ linePencil P := Set.mem_toFinset.mp hL
  let LU : Submodule F V := (L.submodule.restrictScalars F) ⊓ U
  let _ : Fintype LU := Fintype.ofFinite LU
  have hPL : P.submodule ≤ L.submodule :=
    (Submodule.mem_projectivization_iff_submodule_le L.submodule P).mp
      (by simpa [Subspace.submodule.symm_apply_apply] using hLp.1)
  have hfib : (Finset.filter (fun u : U ↦ φ u = L) T).card =
      (Finset.univ.filter fun w : LU ↦ w.val ∉ PU).card := by
    refine Finset.card_bij (fun u hu ↦ (⟨u.val, ⟨?_, u.property⟩⟩ : LU))
      (fun u hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : LU → V) h)) ?_
    · have huP : u.val ∉ P.submodule :=
        fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 ⟨h, u.property⟩
      have hu0 : u.val ≠ 0 := fun h ↦ huP (h ▸ zero_mem _)
      have hjoin : joinLine P (mk E u.val hu0) = L := by
        have hφ := (Finset.mem_filter.mp hu).2
        change (if h : u.val = 0 then ⊥ else joinLine P (mk E u.val h)) = L at hφ
        rwa [dite_eq_right (fun h ↦ (hu0 h).elim)] at hφ
      exact hjoin ▸ (Subspace.mem_submodule_iff _ hu0).mpr (mem_joinLine_right P _)
    · intro w hw
      have hwP : w.val ∉ P.submodule := fun h ↦ (Finset.mem_filter.mp hw).2 ⟨h, w.property.2⟩
      have hw0 : w.val ≠ 0 := fun h ↦ hwP (h ▸ zero_mem _)
      have hne : mk E w.val hw0 ≠ P := fun h ↦
        hwP (by rw [← h, submodule_mk]; exact Submodule.mem_span_singleton_self w.val)
      refine ⟨⟨w.val, w.property.2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, ?_⟩, rfl⟩
      change (if h : w.val = 0 then ⊥ else joinLine P (mk E w.val h)) = L
      rw [dite_eq_right (fun h ↦ (hw0 h).elim)]
      have hmemL := (Subspace.mem_submodule_iff L hw0).mp w.property.1
      exact (eq_joinLine_of_mem_linePencil hLp hmemL hne).symm
  rw [hfib, card_filter_notMem_subspace LU PU (inf_le_inf_right U hPL), hdimPU, pow_one]

/-- **Pencil counting identity (sum form)**: for $\dim_E V \ge 2$, any $U \le_F V$, and any point
$P$ of weight $1$, writing $\theta = \mathrm{qSum}(|E|, \dim_E V - 1)$,
$\sum_{L \in \mathrm{linePencil}(P)} |F|^{\dim_F(L \cap U)} = |F|^{\dim_F U} + |F| (\theta - 1)$.
-/
theorem sum_pow_finrank_inter_linePencil_eq [Finite E] [FiniteDimensional E V]
    (hr : 2 ≤ Module.finrank E V) {U : Submodule F V} {P : ℙ E V} [Fintype (linePencil P)]
    (hwP : linearSetWeight E U P = 1) :
    ∑ L ∈ (linePencil P).toFinset,
        Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) =
      Nat.card F ^ Module.finrank F U +
        Nat.card F * (qSum (Nat.card E) (Module.finrank E V - 1) - 1) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hpencil : (linePencil P).toFinset.card = qSum (Nat.card E) (Module.finrank E V - 1) := by
    rw [← Set.ncard_eq_toFinset_card' (linePencil P), ncard_linePencil]
  have hθ_pos : 1 ≤ qSum (Nat.card E) (Module.finrank E V - 1) :=
    qSum_pos (Nat.one_le_of_lt Finite.one_lt_card) (by omega)
  have hU1 : 1 ≤ Module.finrank F U := by
    have := linearSetWeight_le_finrank_submodule U P; omega
  have hsub := sum_pow_finrank_inter_linePencil_sub (E := E) hwP
  have hadd : ∑ L ∈ (linePencil P).toFinset,
        Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) =
      (Nat.card F ^ Module.finrank F U - Nat.card F) +
        Nat.card F * qSum (Nat.card E) (Module.finrank E V - 1) := by
    rw [← hsub, ← hpencil, mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L hL ↦ (Nat.sub_add_cancel ?_).symm
    have hPL : P.submodule ≤ L.submodule :=
      (Submodule.mem_projectivization_iff_submodule_le L.submodule P).mp
        (by simpa [Subspace.submodule.symm_apply_apply] using (Set.mem_toFinset.mp hL).1)
    have h1 : 1 ≤ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) := by
      have hPL' : P.submodule.restrictScalars F ≤ L.submodule.restrictScalars F := fun _ hx ↦ hPL hx
      have hle := Submodule.finrank_mono (inf_le_inf_right U hPL')
      change linearSetWeight E U P ≤ _ at hle; omega
    simpa only [pow_one] using Nat.pow_le_pow_right hq.le h1
  have hqU : Nat.card F ≤ Nat.card F ^ Module.finrank F U := by
    simpa only [pow_one] using Nat.pow_le_pow_right hq.le hU1
  have hqθ : Nat.card F * (qSum (Nat.card E) (Module.finrank E V - 1) - 1) + Nat.card F =
      Nat.card F * qSum (Nat.card E) (Module.finrank E V - 1) := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hθ_pos]
  omega

omit [Algebra F E] [IsScalarTower F E V] in
private lemma ncard_linearSet_sdiff_singleton_eq_sum_linePencil
    (U : Submodule F V) (P : ℙ E V) [Fintype (linePencil P)] [Finite (ℙ E V)] :
    (linearSet E U \ {P}).ncard =
      ∑ L ∈ (linePencil P).toFinset,
        (((L : Set (ℙ E V)) ∩ linearSet E U) \ {P}).ncard := by
  classical
  let s := (linePencil P).toFinset
  let f : Subspace E V → Finset (ℙ E V) := fun L ↦
    (Set.toFinite (((L : Set (ℙ E V)) ∩ linearSet E U) \ {P})).toFinset
  have hdisj : (s : Set (Subspace E V)).PairwiseDisjoint f := fun L₁ hL₁ L₂ hL₂ hne ↦ by
    change Disjoint (f L₁) (f L₂); rw [Finset.disjoint_left]; intro Q hQ₁ hQ₂
    have h1 := (Set.Finite.mem_toFinset _).mp hQ₁; have h2 := (Set.Finite.mem_toFinset _).mp hQ₂
    exact Set.disjoint_left.mp
      (linePencil_pairwiseDisjoint P (Set.mem_toFinset.mp hL₁) (Set.mem_toFinset.mp hL₂) hne)
      ⟨h1.1.1, h1.2⟩ ⟨h2.1.1, h2.2⟩
  have hbiUnion : s.biUnion f = (Set.toFinite (linearSet E U \ {P})).toFinset := by
    ext Q; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_inter_iff,
      Set.mem_singleton_iff, s, f]
    exact ⟨fun ⟨_, _, ⟨_, hQU⟩, hQP⟩ ↦ ⟨hQU, hQP⟩, fun ⟨hQU, hQP⟩ ↦
      ⟨joinLine P Q, Set.mem_toFinset.mpr (joinLine_mem_linePencil hQP),
        ⟨mem_joinLine_right P Q, hQU⟩, hQP⟩⟩
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← hbiUnion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun L _ ↦ (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

private lemma pow_le_mul_ncard_inter_line [Finite E] [FiniteDimensional E V]
    {U : Submodule F V} {P : ℙ E V} (hPU : P ∈ linearSet E U) (hwP : linearSetWeight E U P = 1)
    {L : Subspace E V} (hL : L ∈ linePencil P)
    (hdim : 2 ≤ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U)) :
    Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) ≤
      Nat.card F * (((L : Set (ℙ E V)) ∩ linearSet E U) \ {P}).ncard := by
  have _ : Finite V := Module.finite_of_finite E; have _ : Finite (ℙ E V) := inferInstance
  let ιE := L.submodule.subtype
  have hιE : Function.Injective ιE := Submodule.subtype_injective _
  let ιF : L.submodule →ₗ[F] V := ιE.restrictScalars F
  have hfin_map : ∀ W : Submodule F L.submodule,
      Module.finrank F W = Module.finrank F (W.map ιF) := fun W ↦
    (LinearEquiv.ofInjective (ιF.comp W.subtype) (hιE.comp W.subtype_injective)).finrank_eq.trans
      (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype])).finrank_eq
  let U_L : Submodule F L.submodule := U.comap ιF
  have hmap_UL : U_L.map ιF = (L.submodule.restrictScalars F) ⊓ U := by
    ext v; simp only [U_L, ιF, ιE, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf,
      Submodule.restrictScalars_mem]
    exact ⟨fun ⟨w, hw, hvw⟩ ↦ ⟨hvw ▸ w.property, hvw ▸ hw⟩,
      fun ⟨hvL, hvU⟩ ↦ ⟨⟨v, hvL⟩, hvU, rfl⟩⟩
  have hfin_UL : Module.finrank F U_L =
      Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) := hmap_UL ▸ hfin_map U_L
  have hP_sub : P.rep ∈ L.submodule :=
    (Subspace.mem_submodule_iff L P.rep_ne_zero).mpr (by rw [P.mk_rep]; exact hL.1)
  let P_L : ℙ E L.submodule :=
    mk E ⟨P.rep, hP_sub⟩ (fun h ↦ P.rep_ne_zero (congrArg Subtype.val h))
  have hmap_PL : map ιE hιE P_L = P := by
    change map ιE hιE (mk E ⟨P.rep, hP_sub⟩ _) = P; rw [map_mk]; exact P.mk_rep
  have himg : map ιE hιE '' linearSet E U_L = (L : Set (ℙ E V)) ∩ linearSet E U := by
    rw [linearSet_inter_subspace, ← hmap_UL]; ext Q; constructor
    · rintro ⟨Q', ⟨u, hu, hu0, rfl⟩, rfl⟩
      exact ⟨u.val, Submodule.mem_map_of_mem hu, fun h ↦ hu0 (Subtype.ext h),
        (map_mk ιE hιE u hu0).symm⟩
    · rintro ⟨v, hv, hv0, rfl⟩; obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
      exact ⟨mk E u (fun h ↦ hv0 (by simp [h])), ⟨u, hu, _, rfl⟩, map_mk ιE hιE u _⟩
  have hPL_mem : P_L ∈ linearSet E U_L :=
    (map_injective _ hιE).mem_set_image.mp (himg.symm ▸ hmap_PL.symm ▸ ⟨hL.1, hPU⟩)
  have hwPL : linearSetWeight E U_L P_L = 1 := by
    have hmap_inf : ((P_L.submodule.restrictScalars F) ⊓ U_L).map ιF =
        (P.submodule.restrictScalars F) ⊓ ((L.submodule.restrictScalars F) ⊓ U) := by
      ext v; simp only [U_L, ιF, ιE, Submodule.mem_map, Submodule.mem_inf,
        Submodule.restrictScalars_mem, Submodule.mem_comap]
      refine ⟨fun ⟨w, ⟨hwP, hwU⟩, hvw⟩ ↦ ⟨?_, hvw ▸ w.property, hvw ▸ hwU⟩,
        fun ⟨hvP, hvL, hvU⟩ ↦ ⟨⟨v, hvL⟩, ⟨?_, hvU⟩, rfl⟩⟩
      · rw [← hvw, ← hmap_PL, Projectivization.submodule_map]
        exact Submodule.mem_map_of_mem hwP
      · rw [← hmap_PL, Projectivization.submodule_map] at hvP
        obtain ⟨w, hwP, hvw⟩ := Submodule.mem_map.mp hvP
        exact (Subtype.ext hvw : w = ⟨v, hvL⟩) ▸ hwP
    rw [linearSetWeight_def, hfin_map, hmap_inf, ← linearSetWeight_def,
      linearSetWeight_inter_subspace L U hL.1, hwP]
  have hbound :=
    pow_add_one_le_ncard_linearSet_line hL.2 (hfin_UL ▸ hdim) ⟨P_L, hPL_mem, hwPL⟩
  rw [hfin_UL, ← Set.ncard_image_of_injective _ (map_injective _ hιE), himg] at hbound
  have hsdiff : (((L : Set (ℙ E V)) ∩ linearSet E U) \ {P}).ncard =
      ((L : Set (ℙ E V)) ∩ linearSet E U).ncard - 1 := by
    rw [Set.ncard_sdiff (s := {P}) (t := (L : Set (ℙ E V)) ∩ linearSet E U)
      (Set.singleton_subset_iff.mpr ⟨hL.1, hPU⟩), Set.ncard_singleton]
  have hpow : Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) =
      Nat.card F *
        Nat.card F ^ (Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hpow]; exact Nat.mul_le_mul_left (Nat.card F) (by omega)

/-- **De Beule–Van de Voorde Minimum Size Theorem**: over finite fields $E / F$ and any
finite-dimensional $E$-vector space $V$, if an $F$-subspace $U \le V$ has $2 \le \dim_F U$ and
contains a projective point $P \in L_U$ of weight $1$, then
$|F|^{\dim_F U - 1} + 1 \le |L_U|$. -/
theorem pow_add_one_le_ncard_linearSet_of_weight_one [Finite E] [FiniteDimensional E V]
    {U : Submodule F V} (hk2 : 2 ≤ Module.finrank F U)
    (hP : ∃ P ∈ linearSet E U, linearSetWeight E U P = 1) :
    Nat.card F ^ (Module.finrank F U - 1) + 1 ≤ (linearSet E U).ncard := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have _ : Finite V := Module.finite_of_finite E; have _ : Finite (ℙ E V) := inferInstance
  have _ : Finite (Subspace E V) :=
    Finite.of_injective (fun L : Subspace E V ↦ (L : Set (ℙ E V))) SetLike.coe_injective
  obtain ⟨P, hPU, hwP⟩ := hP; let _ : Fintype (linePencil P) := Fintype.ofFinite _
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hnotle : ¬ (U ≤ P.submodule.restrictScalars F) := fun hle ↦ by
    have : Module.finrank F U ≤ linearSetWeight E U P := by
      rw [linearSetWeight_def, inf_eq_right.mpr hle]
    omega
  obtain ⟨u, huU, huP⟩ := not_le_iff_exists_mem_notMem.mp hnotle
  have hu0 : u ≠ 0 := fun h ↦ huP (h ▸ zero_mem _)
  have hne : mk E u hu0 ≠ P := fun h ↦
    huP (by rw [← h, submodule_mk]; exact Submodule.mem_span_singleton_self u)
  let L₀ := joinLine P (mk E u hu0)
  have hL₀ : L₀ ∈ linePencil P := joinLine_mem_linePencil hne
  have hL₀_mem : L₀ ∈ (linePencil P).toFinset := Set.mem_toFinset.mpr hL₀
  have hL₀_dim : 2 ≤ Module.finrank F ↥((L₀.submodule.restrictScalars F) ⊓ U) := by
    have hstrict : (P.submodule.restrictScalars F) ⊓ U <
        (L₀.submodule.restrictScalars F) ⊓ U := by
      refine lt_of_le_of_ne (inf_le_inf_right U ?_) fun heq ↦ huP ?_
      · exact (Submodule.mem_projectivization_iff_submodule_le L₀.submodule P).mp
          (by simpa [Subspace.submodule.symm_apply_apply] using hL₀.1)
      · have huL₀ : u ∈ (L₀.submodule.restrictScalars F) ⊓ U :=
          ⟨(Subspace.mem_submodule_iff L₀ hu0).mpr (mem_joinLine_right P (mk E u hu0)), huU⟩
        exact (heq ▸ huL₀).1
    have hlt := Submodule.finrank_lt_finrank_of_lt hstrict
    change linearSetWeight E U P < _ at hlt; omega
  have hvec := sum_pow_finrank_inter_linePencil_sub (E := E) hwP
  have hpt := ncard_linearSet_sdiff_singleton_eq_sum_linePencil (F := F) (E := E) U P
  have hsum_le : Nat.card F ^ Module.finrank F U ≤ Nat.card F * (linearSet E U \ {P}).ncard := by
    rw [hpt, Finset.mul_sum, ← Finset.add_sum_erase _ _ hL₀_mem]
    rw [← Finset.add_sum_erase _ _ hL₀_mem] at hvec
    have hL₀_le := pow_le_mul_ncard_inter_line hPU hwP hL₀ hL₀_dim
    have herase : ∑ L ∈ (linePencil P).toFinset.erase L₀,
        (Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) - Nat.card F) ≤
        ∑ L ∈ (linePencil P).toFinset.erase L₀,
          Nat.card F * (((L : Set (ℙ E V)) ∩ linearSet E U) \ {P}).ncard :=
      Finset.sum_le_sum fun L hL ↦ by
        by_cases h2 : 2 ≤ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U)
        · exact (Nat.sub_le _ _).trans (pow_le_mul_ncard_inter_line hPU hwP
            (Set.mem_toFinset.mp (Finset.mem_of_mem_erase hL)) h2)
        · have : Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) ≤
              Nat.card F := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega) (by omega : _ ≤ 1)
          omega
    have hq_U : Nat.card F ≤ Nat.card F ^ Module.finrank F U := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ Module.finrank F U)
    have hq_L₀ : Nat.card F ≤
        Nat.card F ^ Module.finrank F ↥((L₀.submodule.restrictScalars F) ⊓ U) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ _)
    omega
  have hpow_fac : Nat.card F ^ Module.finrank F U =
      Nat.card F * Nat.card F ^ (Module.finrank F U - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsdiff_ge := Nat.le_of_mul_le_mul_left (hpow_fac ▸ hsum_le) (by omega)
  have hsdiff_eq : (linearSet E U \ {P}).ncard = (linearSet E U).ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hPU), Set.ncard_singleton]
  have hpos : 0 < (linearSet E U).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨P, hPU⟩
  omega

/-- **Higher-dimensional minimum-size corollary**: in $\mathbb{P}_E(V)$ with $r = \dim_E V \ge 2$
and $n = [E : F]$, if an $F$-subspace $U \le V$ has $\dim_F U = (r - 2)n + k$ with $2 \le k$ and
contains a point $P \in L_U$ of weight $1$, then
$|F|^{(r - 2)n + k - 1} + \mathrm{qSum}(|E|, r - 1) \le |L_U|$. -/
theorem pow_add_qSum_le_ncard_linearSet_of_weight_one [Finite E] [FiniteDimensional E V]
    (hr : 2 ≤ Module.finrank E V) {k : ℕ} (hk : 2 ≤ k) {U : Submodule F V}
    (hU : Module.finrank F U = (Module.finrank E V - 2) * Module.finrank F E + k)
    (hP : ∃ P ∈ linearSet E U, linearSetWeight E U P = 1) :
    Nat.card F ^ ((Module.finrank E V - 2) * Module.finrank F E + k - 1) +
        qSum (Nat.card E) (Module.finrank E V - 1) ≤
      (linearSet E U).ncard := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have _ : Finite V := Module.finite_of_finite E; have _ : Finite (ℙ E V) := inferInstance
  have _ : Finite (Subspace E V) :=
    Finite.of_injective (fun L : Subspace E V ↦ (L : Set (ℙ E V))) SetLike.coe_injective
  obtain ⟨P, hPU, hwP⟩ := hP; let _ : Fintype (linePencil P) := Fintype.ofFinite _
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hdimV : Module.finrank F V = Module.finrank E V * Module.finrank F E := by
    rw [← Module.finrank_mul_finrank F E V, mul_comm]
  have hline_ge : ∀ L ∈ (linePencil P).toFinset,
      k ≤ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) := fun L hL ↦ by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (L.submodule.restrictScalars F) U
    have hdimL : Module.finrank F ↥(L.submodule.restrictScalars F) = 2 * Module.finrank F E := by
      have h1 := Module.finrank_mul_finrank F E L.submodule
      rw [(Set.mem_toFinset.mp hL).2, mul_comm] at h1; exact h1.symm
    have hsup : Module.finrank F ↥((L.submodule.restrictScalars F) ⊔ U) ≤
        Module.finrank E V * Module.finrank F E := hdimV ▸ Submodule.finrank_le _
    have hmul : 2 * Module.finrank F E + (Module.finrank E V - 2) * Module.finrank F E =
        Module.finrank E V * Module.finrank F E := by rw [← add_mul, Nat.add_sub_of_le hr]
    omega
  have hpencil_card :
      (linePencil P).toFinset.card = qSum (Nat.card E) (Module.finrank E V - 1) := by
    rw [← Set.ncard_eq_toFinset_card' (linePencil P), ncard_linePencil]
  have hsum_pow : ∑ L ∈ (linePencil P).toFinset,
        Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) =
      (Nat.card F ^ Module.finrank F U - Nat.card F) +
        Nat.card F * qSum (Nat.card E) (Module.finrank E V - 1) := by
    rw [← sum_pow_finrank_inter_linePencil_sub (E := E) hwP, ← hpencil_card, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L hL ↦ (Nat.sub_add_cancel ?_).symm
    have := hline_ge L hL
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ _)
  have hsum_le : ∑ L ∈ (linePencil P).toFinset,
        Nat.card F ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ U) ≤
      Nat.card F * (linearSet E U \ {P}).ncard := by
    rw [ncard_linearSet_sdiff_singleton_eq_sum_linePencil (F := F) (E := E) U P, Finset.mul_sum]
    exact Finset.sum_le_sum fun L hL ↦
      pow_le_mul_ncard_inter_line hPU hwP (Set.mem_toFinset.mp hL) (hk.trans (hline_ge L hL))
  have hθ_pos : 1 ≤ qSum (Nat.card E) (Module.finrank E V - 1) :=
    qSum_pos (Nat.one_le_of_lt Finite.one_lt_card) (by omega)
  have hpow_fac : Nat.card F ^ Module.finrank F U =
      Nat.card F * Nat.card F ^ (Module.finrank F U - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hmul_le : Nat.card F * (Nat.card F ^ (Module.finrank F U - 1) +
        (qSum (Nat.card E) (Module.finrank E V - 1) - 1)) ≤
      Nat.card F * (linearSet E U \ {P}).ncard := by
    have hq_le : Nat.card F ≤ Nat.card F ^ Module.finrank F U := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ Module.finrank F U)
    have hθmul : Nat.card F ≤ Nat.card F * qSum (Nat.card E) (Module.finrank E V - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hrhs : Nat.card F * (Nat.card F ^ (Module.finrank F U - 1) +
          (qSum (Nat.card E) (Module.finrank E V - 1) - 1)) =
        (Nat.card F ^ Module.finrank F U - Nat.card F) +
          Nat.card F * qSum (Nat.card E) (Module.finrank E V - 1) := by
      rw [mul_add, ← hpow_fac, Nat.mul_sub_left_distrib, mul_one]; omega
    exact hrhs ▸ hsum_pow ▸ hsum_le
  have hsdiff_ge := Nat.le_of_mul_le_mul_left hmul_le (by omega)
  have hsdiff_eq : (linearSet E U \ {P}).ncard = (linearSet E U).ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hPU), Set.ncard_singleton]
  have hpos : 0 < (linearSet E U).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨P, hPU⟩
  rw [← hU]; omega

end DeBeuleVanDeVoorde

/-! ### 5. Concrete Sharpness and Necessity Witnesses on `GaloisField 2 2` -/

section Witnesses

private abbrev GF4 := GaloisField 2 2

private noncomputable def gf4Frob : GF4 →ₗ[ZMod 2] GF4 where
  toFun x := x ^ 2
  map_add' x y := by
    have _ : CharP GF4 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) GF4).injective 2
    exact add_pow_char x y 2
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow]
    have hc : c ^ 2 = c := by fin_cases c <;> rfl
    rw [hc]

/-- **Sharpness witness**: over `ZMod 2` inside
`ℙ (GaloisField 2 2) (GaloisField 2 2 × GaloisField 2 2)`, the graph of the Frobenius map
$x \mapsto x^2$ has $\dim_{\mathbb{F}_2} U = 2$, admits a weight-$1$ point, and attains exact
equality $|L_U| = 2^{2 - 1} + 1 = 3$. -/
theorem exists_sharp_minimumSize_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (GaloisField 2 2 × GaloisField 2 2),
      Module.finrank (ZMod 2) U = 2 ∧
      (∃ P ∈ linearSet (GaloisField 2 2) U, linearSetWeight (GaloisField 2 2) U P = 1) ∧
      (linearSet (GaloisField 2 2) U).ncard =
        Nat.card (ZMod 2) ^ (Module.finrank (ZMod 2) U - 1) + 1 := by
  let U := LinearMap.graph gf4Frob
  have hdimU : Module.finrank (ZMod 2) U = 2 := by
    rw [finrank_linearMap_graph, GaloisField.finrank 2 two_ne_zero]
  have h1_mem : mk GF4 ((1 : GF4), (1 : GF4)) (by simp) ∈ linearSet GF4 U :=
    (mk_one_mem_linearSet_graph_iff gf4Frob 1).mpr ⟨1, one_ne_zero, by simp [gf4Frob]⟩
  have h1_wt : linearSetWeight GF4 U (mk GF4 ((1 : GF4), (1 : GF4)) (by simp)) = 1 := by
    rw [linearSetWeight_graph_mk_one]
    have hker : LinearMap.ker (gf4Frob - (1 : GF4) • (LinearMap.id : GF4 →ₗ[ZMod 2] GF4)) =
        Submodule.span (ZMod 2) {(1 : GF4)} := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, one_smul, sub_eq_zero,
        Submodule.mem_span_singleton, gf4Frob, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · rcases mul_eq_zero.mp (by linear_combination hx : x * (x - 1) = 0) with rfl | h1
        · exact ⟨0, by simp⟩
        · exact ⟨1, by rw [one_smul, sub_eq_zero.mp h1]⟩
      · rw [← hc, Algebra.smul_def, mul_one, ← map_pow]
        have hc2 : c ^ 2 = c := by fin_cases c <;> rfl
        rw [hc2]
    rw [hker, finrank_span_singleton (one_ne_zero : (1 : GF4) ≠ 0)]
  have hcard : (linearSet GF4 U).ncard = 3 := by
    have himg : (fun d : GF4 ↦ mk GF4 ((1 : GF4), d) (by simp)) '' ({0}ᶜ : Set GF4) =
        linearSet GF4 U := by
      ext P; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨d, hd0, hP⟩ ↦ hP ▸ (mk_one_mem_linearSet_graph_iff gf4Frob d).mpr
          ⟨d, hd0, by simp [gf4Frob, sq, mul_div_cancel_right₀ _ hd0]⟩, fun hP ↦ ?_⟩
      obtain ⟨d, hd⟩ := exists_mk_one_eq_of_ne_zero_one
        (fun h ↦ mk_zero_one_notMem_linearSet_graph gf4Frob (h ▸ hP))
      obtain ⟨x, hx0, hdiv⟩ := (mk_one_mem_linearSet_graph_iff gf4Frob d).mp (hd.symm ▸ hP)
      refine ⟨d, ?_, hd⟩
      rw [← hdiv]; simpa [gf4Frob, sq, mul_div_cancel_right₀ _ hx0] using hx0
    rw [← himg, Set.ncard_image_of_injective _ mk_one_injective, Set.compl_eq_univ_sdiff,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ _)), Set.ncard_univ,
      Set.ncard_singleton, GaloisField.card 2 2 two_ne_zero]; norm_num
  refine ⟨U, hdimU, ⟨mk GF4 ((1 : GF4), (1 : GF4)) (by simp), h1_mem, h1_wt⟩, ?_⟩
  rw [hcard, hdimU, Nat.card_zmod]; norm_num

/-- **Necessity of the weight-$1$ hypothesis**: over `ZMod 2` inside
`ℙ (GaloisField 2 2) (GaloisField 2 2 × GaloisField 2 2)`, `LinearMap.graph LinearMap.id` has
$\dim_{\mathbb{F}_2} U = 2$, no point of weight $1$, and cardinality $1 < 2^{2 - 1} + 1 = 3$. -/
theorem exists_lt_minimumSize_without_weight_one_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (GaloisField 2 2 × GaloisField 2 2),
      Module.finrank (ZMod 2) U = 2 ∧
      (∀ P ∈ linearSet (GaloisField 2 2) U, linearSetWeight (GaloisField 2 2) U P ≠ 1) ∧
      (linearSet (GaloisField 2 2) U).ncard <
        Nat.card (ZMod 2) ^ (Module.finrank (ZMod 2) U - 1) + 1 := by
  let idF : GF4 →ₗ[ZMod 2] GF4 := LinearMap.id
  let U := LinearMap.graph idF
  have hdimU : Module.finrank (ZMod 2) U = 2 := by
    rw [finrank_linearMap_graph, GaloisField.finrank 2 two_ne_zero]
  have hL_eq : linearSet GF4 U = {mk GF4 ((1 : GF4), (1 : GF4)) (by simp)} := by
    ext P; simp only [Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨y, z⟩, hxy, hne, hP⟩ ↦ ?_, fun hP ↦
      hP ▸ (mk_one_mem_linearSet_graph_iff idF 1).mpr ⟨1, one_ne_zero, by simp [idF]⟩⟩
    have hy : z = y := (LinearMap.mem_graph_iff idF (y, z)).mp hxy
    subst hy; exact hP ▸ (mk_eq_mk_iff' GF4 _ _ hne (by simp)).mpr ⟨z, by simp⟩
  have hwt : linearSetWeight GF4 U (mk GF4 ((1 : GF4), (1 : GF4)) (by simp)) = 2 := by
    rw [linearSetWeight_graph_mk_one, one_smul, sub_self, LinearMap.ker_zero, finrank_top,
      GaloisField.finrank 2 two_ne_zero]
  refine ⟨U, hdimU, fun P hP ↦ ?_, ?_⟩
  · rw [hL_eq, Set.mem_singleton_iff] at hP; rw [hP, hwt]; omega
  · rw [hL_eq, Set.ncard_singleton, hdimU, Nat.card_zmod]; norm_num

end Witnesses

end Projectivization
