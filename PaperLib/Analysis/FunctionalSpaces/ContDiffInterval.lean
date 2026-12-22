module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.UniformLimitsDeriv

/-!
# Banach Spaces of Continuously Differentiable Functions on Compact Intervals

This module develops the real normed and Banach spaces $C^k([a, b], F)$ (`ContDiffIcc k a b F`) of
$k$-times continuously differentiable maps on compact intervals $[a, b] \subseteq \mathbb{R}$ valued
in a real normed vector space $F$. No order hypothesis on $a, b \in \mathbb{R}$ is baked into the
typeclass or carrier parameters, so nondegenerate intervals $a < b$, degenerate singletons $a = b$,
and empty intervals $b < a$ carry `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace`
instances uniformly without `[Fact ...]` assumptions.

## Main declarations

* `ContDiffIcc`: the type of maps $u : [a, b] \to F$ admitting a `ContDiffOn ℝ k` ambient
  extension to $\mathbb{R}$, equipped with `FunLike` and `ContinuousMapClass`.
* `ContDiffIcc.extend`, `ContDiffIcc.ofContDiffOn`: canonical clamping extension $\mathbb{R} \to F$
  and constructor from an ambient `ContDiffOn ℝ k` map.
* `ContDiffIcc.derivMap`, `ContDiffIcc.derivMapCLM`, `ContDiffIcc.ofJet`: iterated within-interval
  derivative maps $D^j_{[a, b]} u \in C([a, b], F)$ ($0 \le j \le k$) and interior continuous-jet
  constructor on $a < b$.
* `ContDiffIcc.jetLinear`, `ContDiffIcc.jetIsometry`, `ContDiffIcc.isClosed_range_jetIsometry`:
  linear isometric embedding $u \mapsto (D^j_{[a, b]} u)_{0 \le j \le k}$ into
  $\prod_{j=0}^k C([a, b], F)$ with closed range, inducing `NormedAddCommGroup`, `NormedSpace ℝ`,
  and `CompleteSpace` instances on `ContDiffIcc k a b F`.
* `ContDiffIcc.norm_two_eq_max`, `ContDiffIcc.norm_derivMap_eq_sSup`: explicit maximum-of-jets norm
  formulas on $C^2([a, b], F)$ and $C^k([a, b], F)$.
* `ContDiffIcc.restrictCLM`, `ContDiffIcc.translateSegment`, `ContDiffIcc.glue`: norm-nonincreasing
  subinterval restriction, continuous history-segment translation $t \mapsto u_t \in C^k([-r, 0],
  F)$, and $C^k$ gluing across an interior junction point $c \in (a, b)$.
* `ContDiffIcc.isCompact_closure_of_bounded_lipschitz_topDeriv`: Arzelà–Ascoli precompactness
  criterion in $C^k([a, b], F)$ for bounded subsets with uniformly Lipschitz top derivatives when
  `ProperSpace F`.
* `ContDiffIcc.not_finiteDimensional_contDiffIcc`, `ContDiffIcc.norm_ofContDiffOn_sq`,
  `ContDiffIcc.not_exists_contDiffIcc_one_abs`: infinite-dimensionality, quadratic norm benchmark,
  and failure of $C^1([-1, 1], \mathbb{R})$ regularity for $t \mapsto |t|$.

## References

* Alessandro Calamai, Gennaro Infante, *On fourth order retarded equations with functional
  boundary conditions: a unified approach*, arXiv:2209.04619 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

/-- The space $C^k([a, b], F)$ of $k$-times continuously differentiable maps on the closed real
interval $[a, b]$ valued in a real normed vector space $F$. -/
structure ContDiffIcc (k : ℕ) (a b : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying map on the closed interval `Set.Icc a b`. -/
  toFun : Set.Icc a b → F
  /-- Existence of an ambient map on `ℝ` that is `C^k` within `Set.Icc a b` and agrees with
  `toFun` at every point of `Set.Icc a b`. -/
  contDiffOn' : ∃ g : ℝ → F, ContDiffOn ℝ k g (Set.Icc a b) ∧ ∀ x : Set.Icc a b, g x = toFun x

namespace ContDiffIcc

section Basic

variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coercion of elements of `ContDiffIcc k a b F` to functions `Set.Icc a b → F`. -/
instance instFunLike : FunLike (ContDiffIcc k a b F) (Set.Icc a b) F where
  coe u := u.toFun
  coe_injective u v h := by
    cases u
    cases v
    congr

@[simp]
theorem toFun_eq_coe (u : ContDiffIcc k a b F) : u.toFun = u := by rfl

@[simp]
theorem coe_mk (f : Set.Icc a b → F)
    (hf : ∃ g : ℝ → F, ContDiffOn ℝ k g (Set.Icc a b) ∧ ∀ x : Set.Icc a b, g x = f x) :
    ⇑(⟨f, hf⟩ : ContDiffIcc k a b F) = f := by rfl

/-- Two elements of `ContDiffIcc k a b F` coincide if they agree at every point of `[a, b]`. -/
@[ext]
theorem ext {u v : ContDiffIcc k a b F} (h : ∀ x : Set.Icc a b, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- Every map in `ContDiffIcc k a b F` is continuous on `Set.Icc a b`. -/
instance instContinuousMapClass : ContinuousMapClass (ContDiffIcc k a b F) (Set.Icc a b) F where
  map_continuous u := by
    obtain ⟨g, hg, heq⟩ := u.contDiffOn'
    have hrest : (Set.Icc a b).domRestrict g = u := funext heq
    rw [← hrest, ← continuousOn_iff_continuous_domRestrict]
    exact hg.continuousOn

/-- Canonical extension of `u : ContDiffIcc k a b F` to an ambient function `ℝ → F`, defined via
`Set.projIcc a b hab` when `a ≤ b` and identically `0` when `b < a`. -/
noncomputable def extend (u : ContDiffIcc k a b F) (t : ℝ) : F :=
  if hab : a ≤ b then u (Set.projIcc a b hab t) else 0

/-- Function-level unfolding of `ContDiffIcc.extend`. -/
theorem extend_def (u : ContDiffIcc k a b F) :
    u.extend = fun t ↦ if hab : a ≤ b then u (Set.projIcc a b hab t) else 0 := by rfl

/-- Pointwise unfolding of `ContDiffIcc.extend`. -/
theorem extend_apply (u : ContDiffIcc k a b F) (t : ℝ) :
    u.extend t = if hab : a ≤ b then u (Set.projIcc a b hab t) else 0 := by rfl

@[simp, grind =]
theorem extend_coe (u : ContDiffIcc k a b F) (x : Set.Icc a b) : u.extend x = u x := by
  have hab : a ≤ b := x.property.1.trans x.property.2
  simp [extend_apply, hab]

/-- On `Set.Icc a b`, `ContDiffIcc.extend` agrees with `u`. -/
theorem extend_of_mem (u : ContDiffIcc k a b F) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    u.extend t = u ⟨t, ht⟩ :=
  u.extend_coe ⟨t, ht⟩

/-- When `a ≤ b`, `ContDiffIcc.extend` coincides with `Set.IccExtend`. -/
theorem extend_eq_IccExtend (u : ContDiffIcc k a b F) (hab : a ≤ b) :
    u.extend = Set.IccExtend hab u := by
  ext t
  simp [extend_apply, hab, Set.IccExtend]

/-- The canonical ambient extension `u.extend` is `C^k` within `Set.Icc a b`. -/
theorem contDiffOn_extend (u : ContDiffIcc k a b F) :
    ContDiffOn ℝ k u.extend (Set.Icc a b) := by
  obtain ⟨g, hg, heq⟩ := u.contDiffOn'
  exact hg.congr fun t ht ↦ (u.extend_of_mem ht).trans (heq ⟨t, ht⟩).symm

/-- The canonical ambient extension `u.extend` is continuous on `ℝ`. -/
theorem continuous_extend (u : ContDiffIcc k a b F) : Continuous u.extend := by
  by_cases hab : a ≤ b
  · rw [u.extend_eq_IccExtend hab]
    exact (map_continuous u).Icc_extend'
  · have hzero : u.extend = 0 := by
      ext t
      simp [extend_apply, hab]
    rw [hzero]
    exact continuous_const

/-- Construct an element of `ContDiffIcc k a b F` by restricting an ambient map `g : ℝ → F` that is
`C^k` within `Set.Icc a b`. -/
def ofContDiffOn (g : ℝ → F) (hg : ContDiffOn ℝ k g (Set.Icc a b)) : ContDiffIcc k a b F where
  toFun x := g x
  contDiffOn' := ⟨g, hg, fun _ ↦ rfl⟩

/-- Definitional characterization of `ContDiffIcc.ofContDiffOn` on `Set.Icc a b`. -/
theorem ofContDiffOn_def (g : ℝ → F) (hg : ContDiffOn ℝ k g (Set.Icc a b)) :
    ⇑(ofContDiffOn g hg) = (Set.Icc a b).domRestrict g := by rfl

@[simp, grind =]
theorem ofContDiffOn_apply (g : ℝ → F) (hg : ContDiffOn ℝ k g (Set.Icc a b))
    (x : Set.Icc a b) : ofContDiffOn g hg x = g x := by rfl

/-- The canonical extension of `ofContDiffOn g hg` agrees with `g` on `Set.Icc a b`. -/
theorem eqOn_extend_ofContDiffOn (g : ℝ → F) (hg : ContDiffOn ℝ k g (Set.Icc a b)) :
    Set.EqOn (ofContDiffOn g hg).extend g (Set.Icc a b) :=
  fun _ ht ↦ extend_of_mem (ofContDiffOn g hg) ht

end Basic

/-! ### Iterated within-interval derivatives and interior continuous-jet constructor -/

section DerivMap

variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `j`-th iterated within-interval derivative $D^j_{[a, b]} u \in C([a, b], F)$ of
`u : ContDiffIcc k a b F` for `j : Fin (k + 1)`. -/
noncomputable def derivMap (j : Fin (k + 1)) (u : ContDiffIcc k a b F) : C(Set.Icc a b, F) where
  toFun := (Set.Icc a b).domRestrict (iteratedDerivWithin j u.extend (Set.Icc a b))
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp <| by
    rcases lt_or_ge a b with hab | hba
    · exact u.contDiffOn_extend.continuousOn_iteratedDerivWithin
        (by exact_mod_cast Fin.is_le j) (uniqueDiffOn_Icc hab)
    · exact (Set.subsingleton_Icc_of_ge hba).continuousOn _

/-- Underlying function of `ContDiffIcc.derivMap`. -/
theorem derivMap_def (j : Fin (k + 1)) (u : ContDiffIcc k a b F) :
    ⇑(u.derivMap j) = fun x : Set.Icc a b ↦ iteratedDerivWithin j u.extend (Set.Icc a b) x := by
  rfl

/-- Pointwise formula identifying `u.derivMap j x` with `iteratedDerivWithin` of `u.extend`. -/
theorem derivMap_apply_eq_iteratedDerivWithin (j : Fin (k + 1)) (u : ContDiffIcc k a b F)
    (x : Set.Icc a b) :
    u.derivMap j x = iteratedDerivWithin j u.extend (Set.Icc a b) x := by rfl

@[simp, grind =]
theorem derivMap_zero_apply (u : ContDiffIcc k a b F) (x : Set.Icc a b) :
    u.derivMap 0 x = u x := by
  simp [derivMap_apply_eq_iteratedDerivWithin]

/-- On `Set.Icc a b`, `derivMap j (ofContDiffOn g hg)` coincides with the `j`-th iterated
within-interval derivative of the ambient map `g`. -/
theorem ofContDiffOn_derivMap_apply (g : ℝ → F) (hg : ContDiffOn ℝ k g (Set.Icc a b))
    (j : Fin (k + 1)) (x : Set.Icc a b) :
    (ofContDiffOn g hg).derivMap j x = iteratedDerivWithin j g (Set.Icc a b) x :=
  iteratedDerivWithin_congr (eqOn_extend_ofContDiffOn g hg) x.property

/-- On a singleton interval `a = b`, every derivative of order `j ≠ 0` vanishes identically. -/
theorem derivMap_eq_zero_of_eq (hab : a = b) {j : Fin (k + 1)} (hj : j ≠ 0)
    (u : ContDiffIcc k a b F) : u.derivMap j = 0 := by
  ext x
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_zero_iff.mpr hj)
  have hsub : (Set.Icc a b).Subsingleton := Set.subsingleton_Icc_of_ge hab.symm.le
  have hnotacc : ¬ AccPt x.val (𝓟 (Set.Icc a b)) := fun hacc ↦ by
    have hEmpty : ({x.val}ᶜ ∩ Set.Icc a b : Set ℝ) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun hyne hy ↦ hyne (hsub hy x.property)
    have hmem : ({x.val}ᶜ ∩ Set.Icc a b : Set ℝ) ∈ 𝓝[≠] x.val ⊓ 𝓟 (Set.Icc a b) :=
      Filter.inter_mem_inf self_mem_nhdsWithin (mem_principal_self _)
    rw [hEmpty] at hmem
    exact hacc.ne (empty_mem_iff_bot.mp hmem)
  rw [derivMap_apply_eq_iteratedDerivWithin, hm, iteratedDerivWithin_succ,
    derivWithin_zero_of_not_accPt hnotacc, zero_apply]

/-- Construct an element of `ContDiffIcc k a b F` on a nondegenerate interval `a < b` from a
continuous interior derivative jet `(J m)_{0 ≤ m ≤ k}`. -/
def ofJet {J : ℕ → ℝ → F} (hab : a < b)
    (hc : ∀ j ≤ k, ContinuousOn (J j) (Set.Icc a b))
    (hd : ∀ j < k, ∀ t ∈ Set.Ioo a b, HasDerivAt (J j) (J (j + 1) t) t) :
    ContDiffIcc k a b F where
  toFun x := J 0 x
  contDiffOn' := by
    refine ⟨J 0, (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
      (uniqueDiffOn_Icc hab)).mpr ⟨fun m hm ↦ ?_, fun m hm t ht ↦ ?_⟩, fun _ ↦ rfl⟩
    · exact (hc m hm).congr
        (TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab (Set.eqOn_refl _ _) hc hd hm)
    · have heq := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab
        (Set.eqOn_refl _ _) hc hd hm.le
      exact ((TauCeti.hasDerivWithinAt_Icc_of_continuousOn (hc m hm.le)
        (hc (m + 1) (Nat.succ_le_of_lt hm)) (hd m hm) ht).congr heq (heq ht)).differentiableWithinAt

/-- Function-level unfolding of `ContDiffIcc.ofJet`. -/
theorem ofJet_def {J : ℕ → ℝ → F} (hab : a < b)
    (hc : ∀ j ≤ k, ContinuousOn (J j) (Set.Icc a b))
    (hd : ∀ j < k, ∀ t ∈ Set.Ioo a b, HasDerivAt (J j) (J (j + 1) t) t) :
    ⇑(ofJet hab hc hd) = (Set.Icc a b).domRestrict (J 0) := by rfl

@[simp, grind =]
theorem ofJet_apply {J : ℕ → ℝ → F} (hab : a < b)
    (hc : ∀ j ≤ k, ContinuousOn (J j) (Set.Icc a b))
    (hd : ∀ j < k, ∀ t ∈ Set.Ioo a b, HasDerivAt (J j) (J (j + 1) t) t)
    (x : Set.Icc a b) :
    ofJet hab hc hd x = J 0 x := by rfl

/-- Every iterated within-interval derivative of `ofJet hab hc hd` coincides with the corresponding
field of the prescribing continuous jet. -/
theorem ofJet_derivMap_apply {J : ℕ → ℝ → F} (hab : a < b)
    (hc : ∀ j ≤ k, ContinuousOn (J j) (Set.Icc a b))
    (hd : ∀ j < k, ∀ t ∈ Set.Ioo a b, HasDerivAt (J j) (J (j + 1) t) t)
    (j : Fin (k + 1)) (x : Set.Icc a b) :
    (ofJet hab hc hd).derivMap j x = J j x := by
  have hext : Set.EqOn (ofJet hab hc hd).extend (J 0) (Set.Icc a b) :=
    fun _ ht ↦ extend_of_mem (ofJet hab hc hd) ht
  rw [derivMap_apply_eq_iteratedDerivWithin, iteratedDerivWithin_congr hext x.property]
  exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab
    (Set.eqOn_refl _ _) hc hd (Fin.is_le j) x.property

end DerivMap

/-! ### Vector-space structure, jet isometry, and Banach completeness -/

section BanachSpace

variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Zero function in `ContDiffIcc k a b F`. -/
instance instZero : Zero (ContDiffIcc k a b F) where
  zero := ofContDiffOn 0 contDiffOn_const

/-- Pointwise addition in `ContDiffIcc k a b F`. -/
instance instAdd : Add (ContDiffIcc k a b F) where
  add u v :=
    { toFun := u + v
      contDiffOn' := by
        obtain ⟨gu, hgu, hu⟩ := u.contDiffOn'
        obtain ⟨gv, hgv, hv⟩ := v.contDiffOn'
        exact ⟨gu + gv, hgu.add hgv, fun x ↦ by simp [hu x, hv x]⟩ }

/-- Pointwise negation in `ContDiffIcc k a b F`. -/
instance instNeg : Neg (ContDiffIcc k a b F) where
  neg u :=
    { toFun := -u
      contDiffOn' := by
        obtain ⟨gu, hgu, hu⟩ := u.contDiffOn'
        exact ⟨-gu, hgu.neg, fun x ↦ by simp [hu x]⟩ }

/-- Pointwise subtraction in `ContDiffIcc k a b F`. -/
instance instSub : Sub (ContDiffIcc k a b F) where
  sub u v :=
    { toFun := u - v
      contDiffOn' := by
        obtain ⟨gu, hgu, hu⟩ := u.contDiffOn'
        obtain ⟨gv, hgv, hv⟩ := v.contDiffOn'
        exact ⟨gu - gv, hgu.sub hgv, fun x ↦ by simp [hu x, hv x]⟩ }

/-- Pointwise scalar multiplication in `ContDiffIcc k a b F` over any scalar type `R` acting
distributively, compatibly, and continuously on `F`. -/
instance instSMul {R : Type*} [DistribSMul R F] [SMulCommClass ℝ R F] [ContinuousConstSMul R F] :
    SMul R (ContDiffIcc k a b F) where
  smul c u :=
    { toFun := c • ⇑u
      contDiffOn' := by
        obtain ⟨gu, hgu, hu⟩ := u.contDiffOn'
        exact ⟨c • gu, hgu.const_smul c, fun x ↦ by simp [hu x]⟩ }

@[simp, grind =]
theorem zero_apply (x : Set.Icc a b) : (0 : ContDiffIcc k a b F) x = 0 := by rfl

@[simp, grind =]
theorem add_apply (u v : ContDiffIcc k a b F) (x : Set.Icc a b) : (u + v) x = u x + v x := by rfl

@[simp, grind =]
theorem neg_apply (u : ContDiffIcc k a b F) (x : Set.Icc a b) : (-u) x = -u x := by rfl

@[simp, grind =]
theorem sub_apply (u v : ContDiffIcc k a b F) (x : Set.Icc a b) : (u - v) x = u x - v x := by rfl

@[simp, grind =]
theorem smul_apply {R : Type*} [DistribSMul R F] [SMulCommClass ℝ R F] [ContinuousConstSMul R F]
    (c : R) (u : ContDiffIcc k a b F) (x : Set.Icc a b) : (c • u) x = c • u x := by rfl

/-- Additive commutative group structure on `ContDiffIcc k a b F`. -/
instance instAddCommGroup : AddCommGroup (ContDiffIcc k a b F) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector-space structure on `ContDiffIcc k a b F`. -/
instance instModule : Module ℝ (ContDiffIcc k a b F) :=
  DFunLike.coe_injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

private lemma extend_add (u v : ContDiffIcc k a b F) :
    (u + v).extend = u.extend + v.extend := by
  ext t
  by_cases hab : a ≤ b <;> simp [extend_apply, hab]

private lemma extend_smul (c : ℝ) (u : ContDiffIcc k a b F) :
    (c • u).extend = c • u.extend := by
  ext t
  by_cases hab : a ≤ b <;> simp [extend_apply, hab]

@[simp, grind =]
theorem derivMap_smul (c : ℝ) (u : ContDiffIcc k a b F) (j : Fin (k + 1)) :
    (c • u).derivMap j = c • u.derivMap j := by
  ext x
  simp [derivMap_apply_eq_iteratedDerivWithin, extend_smul]

@[simp, grind =]
theorem derivMap_zero (j : Fin (k + 1)) :
    (0 : ContDiffIcc k a b F).derivMap j = 0 := by
  have h := derivMap_smul (0 : ℝ) (0 : ContDiffIcc k a b F) j
  simpa only [zero_smul] using h

@[simp, grind =]
theorem derivMap_add (u v : ContDiffIcc k a b F) (j : Fin (k + 1)) :
    (u + v).derivMap j = u.derivMap j + v.derivMap j := by
  rcases lt_trichotomy a b with hab | hab | hba
  · ext x
    rw [derivMap_apply_eq_iteratedDerivWithin, extend_add,
      iteratedDerivWithin_add x.property (uniqueDiffOn_Icc hab)
        ((u.contDiffOn_extend x x.property).of_le (by exact_mod_cast Fin.is_le j))
        ((v.contDiffOn_extend x x.property).of_le (by exact_mod_cast Fin.is_le j))]
    rfl
  · by_cases hj : j = 0
    · subst hj
      ext x
      simp
    · simp [derivMap_eq_zero_of_eq hab hj]
  · ext x
    exact False.elim (lt_irrefl a ((x.property.1.trans x.property.2).trans_lt hba))

@[simp, grind =]
theorem derivMap_neg (u : ContDiffIcc k a b F) (j : Fin (k + 1)) :
    (-u).derivMap j = -u.derivMap j := by
  have h := derivMap_smul (-1 : ℝ) u j
  simpa only [neg_one_smul] using h

@[simp, grind =]
theorem derivMap_sub (u v : ContDiffIcc k a b F) (j : Fin (k + 1)) :
    (u - v).derivMap j = u.derivMap j - v.derivMap j := by
  rw [sub_eq_add_neg, derivMap_add, derivMap_neg, sub_eq_add_neg]

/-- Linear jet map $u \mapsto (D^j_{[a, b]} u)_{0 \le j \le k}$ from `ContDiffIcc k a b F` into
`Fin (k + 1) → C(Set.Icc a b, F)`. -/
noncomputable def jetLinear :
    ContDiffIcc k a b F →ₗ[ℝ] Fin (k + 1) → C(Set.Icc a b, F) where
  toFun u j := u.derivMap j
  map_add' u v := by
    ext j x
    simp
  map_smul' c u := by
    ext j x
    simp

/-- Definitional unfolding of `ContDiffIcc.jetLinear`. -/
theorem jetLinear_def (u : ContDiffIcc k a b F) :
    jetLinear u = fun j : Fin (k + 1) ↦ u.derivMap j := by rfl

@[simp, grind =]
theorem jetLinear_apply (u : ContDiffIcc k a b F) (j : Fin (k + 1)) :
    jetLinear u j = u.derivMap j := by rfl

/-- Injectivity of `ContDiffIcc.jetLinear`. -/
theorem jetLinear_injective :
    Function.Injective (jetLinear (k := k) (a := a) (b := b) (F := F)) := by
  intro u v huv
  ext x
  have h0 := congr_fun huv 0
  simpa using congr_arg (fun f : C(Set.Icc a b, F) ↦ f x) h0

/-- Maximum-jet `NormedAddCommGroup` structure on `ContDiffIcc k a b F`, induced along the
injective linear jet map `ContDiffIcc.jetLinear`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ContDiffIcc k a b F) :=
  NormedAddCommGroup.induced (ContDiffIcc k a b F)
    (Fin (k + 1) → C(Set.Icc a b, F)) jetLinear jetLinear_injective

/-- Real `NormedSpace` structure on `ContDiffIcc k a b F`. -/
instance instNormedSpace : NormedSpace ℝ (ContDiffIcc k a b F) where
  norm_smul_le c u := by
    change ‖jetLinear (c • u)‖ ≤ ‖c‖ * ‖jetLinear u‖
    rw [map_smul]
    exact norm_smul_le c (jetLinear u)

/-- Linear isometric embedding $\mathcal{J}_k : C^k([a, b], F) \to \prod_{j=0}^k C([a, b], F)$
sending `u` to `(u.derivMap j)_{0 ≤ j ≤ k}`. -/
noncomputable def jetIsometry :
    ContDiffIcc k a b F →ₗᵢ[ℝ] Fin (k + 1) → C(Set.Icc a b, F) where
  toLinearMap := jetLinear
  norm_map' _ := rfl

/-- Definitional unfolding of `ContDiffIcc.jetIsometry`. -/
theorem jetIsometry_def (u : ContDiffIcc k a b F) :
    jetIsometry u = fun j : Fin (k + 1) ↦ u.derivMap j := by rfl

@[simp, grind =]
theorem jetIsometry_apply (u : ContDiffIcc k a b F) (j : Fin (k + 1)) :
    jetIsometry u j = u.derivMap j := by rfl

@[simp]
theorem toLinearMap_jetIsometry :
    (jetIsometry (k := k) (a := a) (b := b) (F := F)).toLinearMap = jetLinear := by rfl

/-- The `j`-th within-interval derivative bundled as a continuous linear map
`ContDiffIcc k a b F →L[ℝ] C(Set.Icc a b, F)`. -/
noncomputable def derivMapCLM (j : Fin (k + 1)) :
    ContDiffIcc k a b F →L[ℝ] C(Set.Icc a b, F) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F)) j).comp
    jetIsometry.toContinuousLinearMap

/-- Definitional unfolding of `ContDiffIcc.derivMapCLM`. -/
theorem derivMapCLM_def (j : Fin (k + 1)) :
    derivMapCLM (k := k) (a := a) (b := b) (F := F) j =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F)) j).comp
        jetIsometry.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem derivMapCLM_apply (j : Fin (k + 1)) (u : ContDiffIcc k a b F) :
    derivMapCLM j u = u.derivMap j := by rfl

/-- The image of `ContDiffIcc.jetIsometry` is a closed subset of
`Fin (k + 1) → C(Set.Icc a b, F)` for all endpoints `a, b : ℝ`. -/
theorem isClosed_range_jetIsometry :
    IsClosed (Set.range (jetIsometry (k := k) (a := a) (b := b) (F := F))) := by
  let Y := Fin (k + 1) → C(Set.Icc a b, F)
  rcases lt_trichotomy a b with hab | hab | hba
  · let Φ : C(Set.Icc a b, F) ≃ₗᵢ[ℝ] (Set.Icc a b →ᵇ F) :=
      ContinuousMap.linearIsometryBoundedOfCompact (Set.Icc a b) F ℝ
    let π : Fin k → Y → (Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F) :=
      fun m J ↦ (Φ (J m.castSucc), Φ (J m.succ))
    let D : Set ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F)) :=
      {P | ∀ t : Set.Icc a b,
        HasDerivWithinAt (fun s : ℝ ↦ P.1 (Set.projIcc a b hab.le s))
          (P.2 t) (Set.Icc a b) t}
    have hclosed : IsClosed (⋂ m : Fin k, π m ⁻¹' D) := by
      refine isClosed_iInter fun m ↦ (TauCeti.isClosed_setOf_hasDerivWithinAt_Icc hab).preimage ?_
      exact (Φ.continuous.comp (continuous_apply m.castSucc)).prodMk
        (Φ.continuous.comp (continuous_apply m.succ))
    suffices h_eq : Set.range (jetIsometry (k := k) (a := a) (b := b) (F := F)) =
        ⋂ m : Fin k, π m ⁻¹' D by
      rwa [h_eq]
    ext J
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨u, rfl⟩ m t
      have hdiff : DifferentiableWithinAt ℝ
          (iteratedDerivWithin m u.extend (Set.Icc a b)) (Set.Icc a b) t :=
        u.contDiffOn_extend.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast m.isLt) (uniqueDiffOn_Icc hab) t t.property
      have hderiv : HasDerivWithinAt (iteratedDerivWithin m u.extend (Set.Icc a b))
          (u.derivMap m.succ t) (Set.Icc a b) t := by
        simpa [derivMap_apply_eq_iteratedDerivWithin, Fin.val_succ, iteratedDerivWithin_succ]
          using hdiff.hasDerivWithinAt
      refine hderiv.congr (fun s hs ↦ ?_) ?_
      · simp [π, Φ, Set.projIcc_of_mem hab.le hs, derivMap_apply_eq_iteratedDerivWithin]
      · simp [π, Φ, derivMap_apply_eq_iteratedDerivWithin]
    · intro hJ
      let Jtilde : ℕ → ℝ → F := fun m s ↦
        if hm : m < k + 1 then J ⟨m, hm⟩ (Set.projIcc a b hab.le s) else 0
      have hc : ∀ m ≤ k, ContinuousOn (Jtilde m) (Set.Icc a b) := by
        intro m hm
        have hmk : m < k + 1 := Nat.lt_succ_of_le hm
        have heq : Jtilde m = fun s ↦ J ⟨m, hmk⟩ (Set.projIcc a b hab.le s) := by
          ext s
          simp only [Jtilde, dite_eq_left_of_eq_true (eq_true hmk)]
        rw [heq]
        exact ((J ⟨m, hmk⟩).continuous.comp continuous_projIcc).continuousOn
      have hd : ∀ m < k, ∀ x ∈ Set.Ioo a b, HasDerivAt (Jtilde m) (Jtilde (m + 1) x) x := by
        intro m hm x hx
        let idx : Fin k := ⟨m, hm⟩
        have h1 : m < k + 1 := by omega
        have h2 : m + 1 < k + 1 := by omega
        have heq : Jtilde m = fun s ↦ J idx.castSucc (Set.projIcc a b hab.le s) := by
          ext s
          simp only [Jtilde, dite_eq_left_of_eq_true (eq_true h1)]
          rfl
        have hval : Jtilde (m + 1) x = J idx.succ ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
          simp only [Jtilde, dite_eq_left_of_eq_true (eq_true h2),
            Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx)]
          rfl
        rw [heq, hval]
        exact (hJ idx ⟨x, Set.Ioo_subset_Icc_self hx⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      refine ⟨ofJet hab hc hd, ?_⟩
      ext j x
      rw [jetIsometry_apply, ofJet_derivMap_apply]
      simp only [Jtilde, dite_eq_left_of_eq_true (eq_true j.isLt), Fin.eta, Set.projIcc_val]
  · have hclosed : IsClosed {J : Y | ∀ j : Fin (k + 1), j ≠ 0 → J j = 0} := by
      have heq : {J : Y | ∀ j : Fin (k + 1), j ≠ 0 → J j = 0} =
          ⋂ (j : Fin (k + 1)) (_ : j ≠ 0), {J : Y | J j = 0} := by
        ext J
        simp
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply j) continuous_const
    suffices h_eq : Set.range (jetIsometry (k := k) (a := a) (b := b) (F := F)) =
        {J : Y | ∀ j : Fin (k + 1), j ≠ 0 → J j = 0} by
      rwa [h_eq]
    ext J
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩ j hj
      exact derivMap_eq_zero_of_eq hab hj u
    · intro hJ
      have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
      have : Subsingleton (Set.Icc a b) := (Set.subsingleton_Icc_of_ge hab.symm.le).coe_sort
      refine ⟨ofContDiffOn (fun _ ↦ J 0 ⟨a, ha⟩) contDiffOn_const, ?_⟩
      ext j x
      by_cases hj : j = 0
      · subst hj
        have hx : x = ⟨a, ha⟩ := Subsingleton.elim x ⟨a, ha⟩
        simp [hx]
      · simp [derivMap_eq_zero_of_eq hab hj, hJ j hj]
  · have : IsEmpty (Set.Icc a b) :=
    ⟨fun x ↦ lt_irrefl a ((x.property.1.trans x.property.2).trans_lt hba)⟩
    have hsub : (Set.range (jetIsometry (k := k) (a := a) (b := b) (F := F))).Subsingleton :=
      Set.subsingleton_of_subsingleton
    exact hsub.isClosed

/-- Banach completeness of `ContDiffIcc k a b F` when the target normed space `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (ContDiffIcc k a b F) := by
  have : ∀ _ : Fin (k + 1), CompleteSpace C(Set.Icc a b, F) := fun _ ↦ by
    refine (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
      (Set.Icc a b) F).completeSpace ?_
    rw [Equiv.range_eq_univ]
    exact isComplete_univ
  exact (completeSpace_iff_isComplete_range jetIsometry.isometry.isUniformInducing).mpr
    isClosed_range_jetIsometry.isComplete

/-- The norm on `ContDiffIcc k a b F` is the product supremum norm of the jet tuple
`fun j : Fin (k + 1) ↦ u.derivMap j`. -/
theorem norm_eq_pi_norm (u : ContDiffIcc k a b F) :
    ‖u‖ = ‖fun j : Fin (k + 1) ↦ u.derivMap j‖ := by rfl

/-- Each within-interval derivative map `u.derivMap j` has uniform norm at most `‖u‖`. -/
theorem norm_derivMap_le (u : ContDiffIcc k a b F) (j : Fin (k + 1)) :
    ‖u.derivMap j‖ ≤ ‖u‖ :=
  norm_le_pi_norm (fun i : Fin (k + 1) ↦ u.derivMap i) j

/-- Pointwise evaluation bound `‖u x‖ ≤ ‖u‖` on `Set.Icc a b`. -/
theorem norm_apply_le (u : ContDiffIcc k a b F) (x : Set.Icc a b) :
    ‖u x‖ ≤ ‖u‖ := by
  rw [← derivMap_zero_apply u x]
  exact (u.derivMap 0).norm_coe_le_norm x |>.trans (u.norm_derivMap_le 0)

/-- Pointwise derivative bound `‖u.derivMap j x‖ ≤ ‖u‖` for all `j` and `x ∈ [a, b]`. -/
theorem norm_derivMap_apply_le (u : ContDiffIcc k a b F) (j : Fin (k + 1)) (x : Set.Icc a b) :
    ‖u.derivMap j x‖ ≤ ‖u‖ :=
  (u.derivMap j).norm_coe_le_norm x |>.trans (u.norm_derivMap_le j)

/-- Explicit maximum-of-three-jets formula for the $C^2([a, b], F)$ norm. -/
theorem norm_two_eq_max (u : ContDiffIcc 2 a b F) :
    ‖u‖ = max (max ‖u.derivMap 0‖ ‖u.derivMap 1‖) ‖u.derivMap 2‖ := by
  refine le_antisymm ?_ (max_le (max_le (u.norm_derivMap_le 0) (u.norm_derivMap_le 1))
    (u.norm_derivMap_le 2))
  rw [norm_eq_pi_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  fin_cases j
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_right _ _

/-- On any nonempty closed interval `a ≤ b`, `‖u.derivMap j‖` equals the supremum of
`‖iteratedDerivWithin j u.extend (Set.Icc a b) t‖` over `t ∈ Set.Icc a b`. -/
theorem norm_derivMap_eq_sSup (hab : a ≤ b) (u : ContDiffIcc k a b F) (j : Fin (k + 1)) :
    ‖u.derivMap j‖ =
      sSup ((fun t ↦ ‖iteratedDerivWithin j u.extend (Set.Icc a b) t‖) '' Set.Icc a b) := by
  let S := (fun t ↦ ‖iteratedDerivWithin j u.extend (Set.Icc a b) t‖) '' Set.Icc a b
  have hne : S.Nonempty := (Set.nonempty_Icc.mpr hab).image _
  have hbdd : BddAbove S := ⟨‖u.derivMap j‖, by
    rintro _ ⟨t, ht, rfl⟩
    exact (u.derivMap j).norm_coe_le_norm ⟨t, ht⟩⟩
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  refine le_antisymm ?_ ?_
  · rw [(u.derivMap j).norm_le_of_nonempty]
    intro x
    exact le_csSup hbdd ⟨x.val, x.property, rfl⟩
  · refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (u.derivMap j).norm_coe_le_norm ⟨t, ht⟩

end BanachSpace

end ContDiffIcc

end

public section

open Filter Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

namespace ContDiffIcc

/-! ### Subinterval restriction, history-segment translation, and $C^k$ gluing -/

section Operations

variable {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear restriction of `ContDiffIcc k a b F` to a subinterval `[c, d] ⊆ [a, b]`. -/
private noncomputable def restrictLinear {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    ContDiffIcc k a b F →ₗ[ℝ] ContDiffIcc k c d F where
  toFun u := ofContDiffOn u.extend (u.contDiffOn_extend.mono (Set.Icc_subset_Icc hac hdb))
  map_add' u v := by
    ext x
    have hx : x.val ∈ Set.Icc a b := Set.Icc_subset_Icc hac hdb x.property
    simp only [ofContDiffOn_apply, add_apply, u.extend_of_mem hx, v.extend_of_mem hx,
      (u + v).extend_of_mem hx]
  map_smul' r u := by
    ext x
    have hx : x.val ∈ Set.Icc a b := Set.Icc_subset_Icc hac hdb x.property
    simp only [ofContDiffOn_apply, RingHom.id_apply, smul_apply, u.extend_of_mem hx,
      (r • u).extend_of_mem hx]

private lemma restrictLinear_derivMap_apply_of_lt {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (hcd : c < d) (u : ContDiffIcc k a b F) (j : Fin (k + 1)) (x : Set.Icc c d) :
    (restrictLinear hac hdb u).derivMap j x =
      u.derivMap j ⟨x.val, Set.Icc_subset_Icc hac hdb x.property⟩ := by
  have hab : a < b := (hac.trans_lt hcd).trans_le hdb
  have hsub : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hac hdb
  let J : ℕ → ℝ → F := fun m ↦ iteratedDerivWithin m u.extend (Set.Icc a b)
  have hzero : Set.EqOn (J 0) (restrictLinear hac hdb u).extend (Set.Icc c d) := by
    intro t ht
    simp [J, restrictLinear, extend_of_mem _ ht, u.extend_of_mem (hsub ht)]
  have hc : ∀ m ≤ k, ContinuousOn (J m) (Set.Icc c d) := fun m hm ↦
    (u.contDiffOn_extend.continuousOn_iteratedDerivWithin (by exact_mod_cast hm)
      (uniqueDiffOn_Icc hab)).mono hsub
  have hd : ∀ m < k, ∀ t ∈ Set.Ioo c d, HasDerivAt (J m) (J (m + 1) t) t := by
    intro m hm t ht
    have htab : t ∈ Set.Ioo a b := Set.Ioo_subset_Ioo hac hdb ht
    exact u.contDiffOn_extend.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hm)
      (Icc_mem_nhds htab.1 htab.2)
  exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hcd hzero hc hd
    (Fin.is_le j) x.property

private lemma norm_restrictLinear_le {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (u : ContDiffIcc k a b F) : ‖restrictLinear hac hdb u‖ ≤ ‖u‖ := by
  rw [norm_eq_pi_norm, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro j
  rw [ContinuousMap.norm_le _ (norm_nonneg u)]
  intro x
  rcases lt_trichotomy c d with hcd | hcd | hdc
  · rw [restrictLinear_derivMap_apply_of_lt hac hdb hcd]
    exact u.norm_derivMap_apply_le j _
  · by_cases hj : j = 0
    · subst hj
      have hx : x.val ∈ Set.Icc a b := Set.Icc_subset_Icc hac hdb x.property
      rw [derivMap_zero_apply]
      change ‖u.extend x.val‖ ≤ ‖u‖
      rw [u.extend_of_mem hx]
      exact u.norm_apply_le _
    · simp [derivMap_eq_zero_of_eq hcd hj]
  · exact False.elim (lt_irrefl c ((x.property.1.trans x.property.2).trans_lt hdc))

/-- Norm-nonincreasing continuous linear restriction map
$C^k([a, b], F) \to C^k([c, d], F)$ for $a \le c$ and $d \le b$. -/
noncomputable def restrictCLM {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    ContDiffIcc k a b F →L[ℝ] ContDiffIcc k c d F :=
  (restrictLinear hac hdb).mkContinuous 1 fun u ↦ by simpa using norm_restrictLinear_le hac hdb u

/-- Pointwise characterization of `ContDiffIcc.restrictCLM`. -/
theorem restrictCLM_def {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (u : ContDiffIcc k a b F) :
    ⇑(restrictCLM hac hdb u) =
      fun x : Set.Icc c d ↦ u ⟨x.val, Set.Icc_subset_Icc hac hdb x.property⟩ := by
  ext x
  simp [restrictCLM, restrictLinear, u.extend_of_mem (Set.Icc_subset_Icc hac hdb x.property)]

@[simp, grind =]
theorem restrictCLM_apply {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (u : ContDiffIcc k a b F) (x : Set.Icc c d) :
    restrictCLM hac hdb u x = u ⟨x.val, Set.Icc_subset_Icc hac hdb x.property⟩ := by
  rw [restrictCLM_def]

/-- On a nondegenerate subinterval `c < d`, restricting commutes with all iterated within-interval
derivatives `derivMap j`. -/
theorem restrictCLM_derivMap_apply_of_lt {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (hcd : c < d)
    (u : ContDiffIcc k a b F) (j : Fin (k + 1)) (x : Set.Icc c d) :
    (restrictCLM hac hdb u).derivMap j x =
      u.derivMap j ⟨x.val, Set.Icc_subset_Icc hac hdb x.property⟩ :=
  restrictLinear_derivMap_apply_of_lt hac hdb hcd u j x

/-- Subinterval restriction is norm-nonincreasing in `ContDiffIcc`. -/
theorem norm_restrictCLM_apply_le {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (u : ContDiffIcc k a b F) :
    ‖restrictCLM hac hdb u‖ ≤ ‖u‖ :=
  norm_restrictLinear_le hac hdb u

/-- Operator norm bound `‖restrictCLM hac hdb‖ ≤ 1`. -/
theorem norm_restrictCLM_le {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    ‖restrictCLM (k := k) (F := F) hac hdb‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- History-segment translation $u_t \in C^k([-r, 0], F)$ defined for $r > 0$,
$u \in C^k([a - r, b], F)$, and $t \in [a, b]$ by $u_t(\theta) = u(t + \theta)$. -/
noncomputable def translateSegment {r a b : ℝ} (hr : 0 < r)
    (u : ContDiffIcc k (a - r) b F) (t : Set.Icc a b) : ContDiffIcc k (-r) 0 F :=
  ofJet (J := fun m s ↦ iteratedDerivWithin m u.extend (Set.Icc (a - r) b) (t.val + s))
    (by linarith [hr])
    (fun m hm ↦ by
      have habr : a - r < b := by linarith [t.property.1, t.property.2, hr]
      exact (u.contDiffOn_extend.continuousOn_iteratedDerivWithin (by exact_mod_cast hm)
        (uniqueDiffOn_Icc habr)).comp (continuousOn_const.add continuousOn_id)
        (fun s hs ↦ ⟨by linarith [t.property.1, hs.1], by linarith [t.property.2, hs.2]⟩))
    (fun m hm s hs ↦ by
      have hts : t.val + s ∈ Set.Ioo (a - r) b :=
        ⟨by linarith [t.property.1, hs.1], by linarith [t.property.2, hs.2]⟩
      have hderiv := u.contDiffOn_extend.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hm)
        (Icc_mem_nhds hts.1 hts.2)
      simpa [Function.comp_def] using hderiv.scomp s ((hasDerivAt_id' s).const_add t.val))

@[simp, grind =]
theorem translateSegment_apply {r a b : ℝ} (hr : 0 < r)
    (u : ContDiffIcc k (a - r) b F) (t : Set.Icc a b) (θ : Set.Icc (-r) 0) :
    translateSegment hr u t θ =
      u ⟨t.val + θ.val, ⟨by linarith [t.property.1, θ.property.1], by linarith [t.property.2,
        θ.property.2]⟩⟩ := by
  have hmem : t.val + θ.val ∈ Set.Icc (a - r) b :=
    ⟨by linarith [t.property.1, θ.property.1], by linarith [t.property.2, θ.property.2]⟩
  simp [translateSegment, u.extend_of_mem hmem]

/-- Function-level characterization of `ContDiffIcc.translateSegment` on `[-r, 0]`. -/
theorem translateSegment_def {r a b : ℝ} (hr : 0 < r)
    (u : ContDiffIcc k (a - r) b F) (t : Set.Icc a b) :
    ⇑(translateSegment hr u t) = fun θ : Set.Icc (-r) 0 ↦
      u ⟨t.val + θ.val, ⟨by linarith [t.property.1, θ.property.1], by linarith [t.property.2,
        θ.property.2]⟩⟩ := by
  ext θ
  exact translateSegment_apply hr u t θ

/-- Iterated within-interval derivatives of the translated history segment `translateSegment hr u t`
are given by translating `u.derivMap j`. -/
theorem translateSegment_derivMap_apply {r a b : ℝ} (hr : 0 < r)
    (u : ContDiffIcc k (a - r) b F) (t : Set.Icc a b) (j : Fin (k + 1)) (θ : Set.Icc (-r) 0) :
    (translateSegment hr u t).derivMap j θ =
      u.derivMap j ⟨t.val +
        θ.val, ⟨by linarith [t.property.1, θ.property.1], by linarith [t.property.2,
          θ.property.2]⟩⟩ := by
  rw [translateSegment, ofJet_derivMap_apply]
  rfl

/-- History-segment translation is norm-nonincreasing: `‖translateSegment hr u t‖ ≤ ‖u‖`. -/
theorem norm_translateSegment_le {r a b : ℝ} (hr : 0 < r)
    (u : ContDiffIcc k (a - r) b F) (t : Set.Icc a b) :
    ‖translateSegment hr u t‖ ≤ ‖u‖ := by
  rw [norm_eq_pi_norm, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro j
  rw [ContinuousMap.norm_le _ (norm_nonneg u)]
  intro θ
  rw [translateSegment_derivMap_apply]
  exact u.norm_derivMap_apply_le j _

/-- Continuity of the history-segment map `t ↦ translateSegment hr u t` from `Set.Icc a b` into
`ContDiffIcc k (-r) 0 F`. -/
theorem continuous_translateSegment {r a b : ℝ} (hr : 0 < r)
    (u : ContDiffIcc k (a - r) b F) :
    Continuous (translateSegment hr u) := by
  by_cases hab : a ≤ b
  · rw [jetIsometry.isometry.isUniformInducing.isInducing.continuous_iff, continuous_pi_iff]
    intro j
    rw [Metric.continuous_iff]
    intro t₁ ε hε
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (u.derivMap j).continuous) ε hε
    refine ⟨δ, hδ, fun t₂ ht₂ ↦ (ContinuousMap.dist_lt_iff hε).mpr fun θ ↦ ?_⟩
    simp only [Function.comp_apply, jetIsometry_apply, translateSegment_derivMap_apply]
    refine hunif ?_
    change |t₂.val + θ.val - (t₁.val + θ.val)| < δ
    have hdist : |t₂.val - t₁.val| < δ := ht₂
    simpa [add_sub_add_right_eq_sub] using hdist
  · have hba : b < a := not_le.mp hab
    have : IsEmpty (Set.Icc a b) :=
      ⟨fun x ↦ lt_irrefl a ((x.property.1.trans x.property.2).trans_lt hba)⟩
    exact continuous_of_discreteTopology

private noncomputable def glueJet {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F) : ℕ → ℝ → F :=
  fun m t ↦
    if hm : m < k + 1 then
      if t ≤ c then u.derivMap ⟨m, hm⟩ (Set.projIcc a c hac.le t)
      else v.derivMap ⟨m, hm⟩ (Set.projIcc c b hcb.le t)
    else 0

private lemma glueJet_eq_left {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    {m : ℕ} (hm : m < k + 1) {t : ℝ} (ht : t ≤ c) :
    glueJet hac hcb u v m t = u.derivMap ⟨m, hm⟩ (Set.projIcc a c hac.le t) := by
  simp [glueJet, hm, ht]

private lemma glueJet_eq_right {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩)
    {m : ℕ} (hm : m < k + 1) {t : ℝ} (ht : c ≤ t) :
    glueJet hac hcb u v m t = v.derivMap ⟨m, hm⟩ (Set.projIcc c b hcb.le t) := by
  rcases eq_or_lt_of_le ht with rfl | hct
  · have hc_left : Set.projIcc a c hac.le c = ⟨c, ⟨hac.le, le_rfl⟩⟩ :=
      Set.projIcc_of_mem hac.le ⟨hac.le, le_rfl⟩
    have hc_right : Set.projIcc c b hcb.le c = ⟨c, ⟨le_rfl, hcb.le⟩⟩ :=
      Set.projIcc_of_mem hcb.le ⟨le_rfl, hcb.le⟩
    rw [glueJet, dite_eq_left_of_eq_true (eq_true hm)]
    simp only [le_rfl, ↓reduceIte, hc_left, hc_right, hmatch ⟨m, hm⟩]
  · simp [glueJet, hm, not_le.mpr hct]

private lemma continuous_glueJet {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩)
    (m : ℕ) (hm : m ≤ k) :
    Continuous (glueJet hac hcb u v m) := by
  have hmk : m < k + 1 := Nat.lt_succ_of_le hm
  have hleft : ContinuousOn (glueJet hac hcb u v m) (Set.Iic c) :=
    (((u.derivMap ⟨m, hmk⟩).continuous.comp continuous_projIcc).continuousOn).congr
      fun t ht ↦ glueJet_eq_left hac hcb u v hmk ht
  have hright : ContinuousOn (glueJet hac hcb u v m) (Set.Ici c) :=
    (((v.derivMap ⟨m, hmk⟩).continuous.comp continuous_projIcc).continuousOn).congr
      fun t ht ↦ glueJet_eq_right hac hcb u v hmatch hmk ht
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := c)]
  exact hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici

private lemma hasDerivAt_glueJet {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩)
    (m : ℕ) (hm : m < k) :
    ∀ t ∈ Set.Ioo a b, HasDerivAt (glueJet hac hcb u v m) (glueJet hac hcb u v (m + 1) t) t := by
  have hm1 : m < k + 1 := by omega
  have hm2 : m + 1 < k + 1 := by omega
  have hleft_ioo : ∀ x ∈ Set.Ioo a c,
      HasDerivAt (glueJet hac hcb u v m) (glueJet hac hcb u v (m + 1) x) x := by
    intro x hx
    have hderiv := u.contDiffOn_extend.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hm)
      (Icc_mem_nhds hx.1 hx.2)
    have hval : glueJet hac hcb u v (m + 1) x =
        iteratedDerivWithin (m + 1) u.extend (Set.Icc a c) x := by
      rw [glueJet_eq_left hac hcb u v hm2 hx.2.le,
        Set.projIcc_of_mem hac.le (Set.Ioo_subset_Icc_self hx)]
      rfl
    rw [hval]
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [glueJet_eq_left hac hcb u v hm1 hy.2.le,
      Set.projIcc_of_mem hac.le (Set.Ioo_subset_Icc_self hy)]
    rfl
  have hright_ioo : ∀ x ∈ Set.Ioo c b,
      HasDerivAt (glueJet hac hcb u v m) (glueJet hac hcb u v (m + 1) x) x := by
    intro x hx
    have hderiv := v.contDiffOn_extend.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hm)
      (Icc_mem_nhds hx.1 hx.2)
    have hval : glueJet hac hcb u v (m + 1) x =
        iteratedDerivWithin (m + 1) v.extend (Set.Icc c b) x := by
      rw [glueJet_eq_right hac hcb u v hmatch hm2 hx.1.le,
        Set.projIcc_of_mem hcb.le (Set.Ioo_subset_Icc_self hx)]
      rfl
    rw [hval]
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [glueJet_eq_right hac hcb u v hmatch hm1 hy.1.le,
      Set.projIcc_of_mem hcb.le (Set.Ioo_subset_Icc_self hy)]
    rfl
  intro t ht
  rcases lt_trichotomy t c with htc | rfl | hct
  · exact hleft_ioo t ⟨ht.1, htc⟩
  · have hc_m := continuous_glueJet hac hcb u v hmatch m hm.le
    have hc_m1 := continuous_glueJet hac hcb u v hmatch (m + 1) (Nat.succ_le_of_lt hm)
    have hdw_left : HasDerivWithinAt (glueJet hac hcb u v m)
        (glueJet hac hcb u v (m + 1) t) (Set.Icc a t) t :=
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn hc_m.continuousOn hc_m1.continuousOn
        hleft_ioo ⟨hac.le, le_rfl⟩
    have hdw_right : HasDerivWithinAt (glueJet hac hcb u v m)
        (glueJet hac hcb u v (m + 1) t) (Set.Icc t b) t :=
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn hc_m.continuousOn hc_m1.continuousOn
        hright_ioo ⟨le_rfl, hcb.le⟩
    have hdw_union := hdw_left.union hdw_right
    rw [Set.Icc_union_Icc_eq_Icc hac.le hcb.le] at hdw_union
    exact hdw_union.hasDerivAt (Icc_mem_nhds hac hcb)
  · exact hright_ioo t ⟨hct, ht.2⟩

/-- Glue `u : ContDiffIcc k a c F` and `v : ContDiffIcc k c b F` across an interior point
`a < c < b` when all iterated within-interval derivatives of orders `0 ≤ j ≤ k` match at `c`. -/
noncomputable def glue {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩) :
    ContDiffIcc k a b F :=
  ofJet (hac.trans hcb)
    (fun m hm ↦ (continuous_glueJet hac hcb u v hmatch m hm).continuousOn)
    (fun m hm ↦ hasDerivAt_glueJet hac hcb u v hmatch m hm)

/-- On `[a, c]`, every iterated within-interval derivative of `glue hac hcb u v hmatch` agrees with
the corresponding derivative of `u`. -/
theorem glue_derivMap_apply_left {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩)
    (j : Fin (k + 1)) (x : Set.Icc a b) (hx : x.val ≤ c) :
    (glue hac hcb u v hmatch).derivMap j x = u.derivMap j ⟨x.val, ⟨x.property.1, hx⟩⟩ := by
  rw [glue, ofJet_derivMap_apply, glueJet_eq_left hac hcb u v j.isLt hx,
    Set.projIcc_of_mem hac.le ⟨x.property.1, hx⟩]

/-- On `[c, b]`, every iterated within-interval derivative of `glue hac hcb u v hmatch` agrees with
the corresponding derivative of `v`. -/
theorem glue_derivMap_apply_right {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩)
    (j : Fin (k + 1)) (x : Set.Icc a b) (hx : c ≤ x.val) :
    (glue hac hcb u v hmatch).derivMap j x = v.derivMap j ⟨x.val, ⟨hx, x.property.2⟩⟩ := by
  rw [glue, ofJet_derivMap_apply, glueJet_eq_right hac hcb u v hmatch j.isLt hx,
    Set.projIcc_of_mem hcb.le ⟨hx, x.property.2⟩]

/-- On `[a, c]`, `glue hac hcb u v hmatch` evaluates to `u`. -/
theorem glue_apply_left {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩)
    (x : Set.Icc a b) (hx : x.val ≤ c) :
    glue hac hcb u v hmatch x = u ⟨x.val, ⟨x.property.1, hx⟩⟩ := by
  simpa using glue_derivMap_apply_left hac hcb u v hmatch 0 x hx

/-- On `[c, b]`, `glue hac hcb u v hmatch` evaluates to `v`. -/
theorem glue_apply_right {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩)
    (x : Set.Icc a b) (hx : c ≤ x.val) :
    glue hac hcb u v hmatch x = v ⟨x.val, ⟨hx, x.property.2⟩⟩ := by
  simpa using glue_derivMap_apply_right hac hcb u v hmatch 0 x hx

/-- Piecewise formula for `ContDiffIcc.glue` at every point of `Set.Icc a b`. -/
theorem glue_def {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩)
    (x : Set.Icc a b) :
    glue hac hcb u v hmatch x =
      if hx : x.val ≤
        c then u ⟨x.val, ⟨x.property.1, hx⟩⟩ else v ⟨x.val, ⟨le_of_not_ge hx, x.property.2⟩⟩ := by
  by_cases hx : x.val ≤ c
  · rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact glue_apply_left hac hcb u v hmatch x hx
  · rw [dite_eq_right_of_eq_false (eq_false hx)]
    exact glue_apply_right hac hcb u v hmatch x (le_of_not_ge hx)

@[simp, grind =]
theorem restrictCLM_glue_left {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩) :
    restrictCLM le_rfl hcb.le (glue hac hcb u v hmatch) = u := by
  ext x
  rw [restrictCLM_apply]
  exact glue_apply_left hac hcb u v hmatch ⟨x.val, ⟨x.property.1,
    x.property.2.trans hcb.le⟩⟩ x.property.2

@[simp, grind =]
theorem restrictCLM_glue_right {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ContDiffIcc k a c F) (v : ContDiffIcc k c b F)
    (hmatch : ∀ j : Fin (k + 1),
      u.derivMap j ⟨c, ⟨hac.le, le_rfl⟩⟩ = v.derivMap j ⟨c, ⟨le_rfl, hcb.le⟩⟩) :
    restrictCLM hac.le le_rfl (glue hac hcb u v hmatch) = v := by
  ext x
  rw [restrictCLM_apply]
  exact glue_apply_right hac hcb u v hmatch ⟨x.val, ⟨hac.le.trans x.property.1,
    x.property.2⟩⟩ x.property.1

end Operations

/-! ### Arzelà–Ascoli precompactness criterion in $C^k([a, b], F)$ -/

section ArzelaAscoli

variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every lower-order derivative `u.derivMap m.castSucc` (`0 ≤ m < k`) is Lipschitz on `[a, b]`
with Lipschitz constant `‖u.derivMap m.succ‖₊`. -/
theorem lipschitzWith_derivMap (u : ContDiffIcc k a b F) (m : Fin k) :
    LipschitzWith ‖u.derivMap m.succ‖₊ (u.derivMap m.castSucc) := by
  rcases lt_or_ge a b with hab | hba
  · have hdiff : DifferentiableOn ℝ (iteratedDerivWithin m u.extend (Set.Icc a b)) (Set.Icc a b) :=
      u.contDiffOn_extend.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast m.isLt) (uniqueDiffOn_Icc hab)
    have hbound : ∀ t ∈ Set.Icc a b,
        ‖derivWithin (iteratedDerivWithin m u.extend (Set.Icc a b)) (Set.Icc a b) t‖₊ ≤
          ‖u.derivMap m.succ‖₊ := by
      intro t ht
      rw [← iteratedDerivWithin_succ]
      exact NNReal.coe_le_coe.mp ((u.derivMap m.succ).norm_coe_le_norm ⟨t, ht⟩)
    have hlip := (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le hdiff hbound
    intro x y
    exact hlip x.property y.property
  · have : Subsingleton (Set.Icc a b) := (Set.subsingleton_Icc_of_ge hba).coe_sort
    intro x y
    rw [Subsingleton.elim x y]
    simp

/-- **Arzelà–Ascoli precompactness criterion in $C^k([a, b], F)$.** When `F` is a proper normed
space, any subset `S ⊆ ContDiffIcc k a b F` that is bounded in the $C^k$ norm and whose top
derivatives `u.derivMap (Fin.last k)` (`u ∈ S`) share a common Lipschitz constant has compact
closure in `ContDiffIcc k a b F`. -/
theorem isCompact_closure_of_bounded_lipschitz_topDeriv [ProperSpace F]
    {S : Set (ContDiffIcc k a b F)}
    (hbdd : ∃ M : ℝ, ∀ u ∈ S, ‖u‖ ≤ M)
    (hlip : ∃ L : ℝ≥0, ∀ u ∈ S, LipschitzWith L (u.derivMap (Fin.last k))) :
    IsCompact (closure S) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨L, hL⟩ := hlip
  let R : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  let Φ := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F
  have hcomp_coord : ∀ j : Fin (k + 1),
      IsCompact (closure ((fun u : ContDiffIcc k a b F ↦ u.derivMap j) '' S)) := by
    intro j
    let Sj : Set C(Set.Icc a b, F) := (fun u : ContDiffIcc k a b F ↦ u.derivMap j) '' S
    let K_j : ℝ≥0 := max R L
    have hlip_j : ∀ f ∈ Φ '' Sj, LipschitzWith K_j f := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      by_cases hj : j = Fin.last k
      · subst hj
        exact (hL u hu).weaken (le_max_right R L)
      · have hlt : (j : ℕ) < k := Nat.lt_of_le_of_ne (Fin.is_le j)
          (fun h ↦ hj (Fin.ext h))
        let m : Fin k := ⟨j, hlt⟩
        have hjm : j = m.castSucc := rfl
        rw [hjm]
        have hsucc_le : ‖u.derivMap m.succ‖₊ ≤ R := by
          change ‖u.derivMap m.succ‖ ≤ max M 0
          exact (u.norm_derivMap_le m.succ).trans ((hM u hu).trans (le_max_left M 0))
        exact (u.lipschitzWith_derivMap m).weaken (hsucc_le.trans (le_max_left R L))
    have hequi : Equicontinuous ((↑) : (Φ '' Sj) → Set.Icc a b → F) := by
      intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      refine Metric.eventually_nhds_iff.mpr ⟨ε / (K_j + 1), div_pos hε (by positivity), ?_⟩
      intro y hy ⟨f, hf⟩
      have hd : dist (f x) (f y) ≤ K_j * dist x y := (hlip_j f hf).dist_le_mul x y
      have hmul : (K_j : ℝ) * dist x y < ε := by
        have h1 : dist x y * ((K_j : ℝ) + 1) < ε :=
          (lt_div_iff₀ (by positivity)).mp (by simpa [dist_comm] using hy)
        nlinarith [dist_nonneg (x := x) (y := y)]
      exact hd.trans_lt hmul
    have hrange : ∀ (f : Set.Icc a b →ᵇ F) (x : Set.Icc a b),
        f ∈ Φ '' Sj → f x ∈ Metric.closedBall (0 : F) R := by
      rintro _ x ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (u.norm_derivMap_apply_le j x).trans ((hM u hu).trans (le_max_left M 0))
    have hcomp_bcf : IsCompact (closure (Φ '' Sj)) :=
      BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F) R)
        (isCompact_closedBall (0 : F) R) (Φ '' Sj) hrange hequi
    let hhomeo := Φ.symm.toHomeomorph
    have himg : hhomeo '' closure (Φ '' Sj) = closure Sj := by
      rw [hhomeo.image_closure, Set.image_image]
      simp [hhomeo]
    rw [← himg]
    exact hcomp_bcf.image hhomeo.continuous
  let K : Set (Fin (k + 1) → C(Set.Icc a b, F)) :=
    Set.univ.pi fun j ↦ closure ((fun u : ContDiffIcc k a b F ↦ u.derivMap j) '' S)
  have hK_comp : IsCompact K := isCompact_univ_pi hcomp_coord
  have hsub : jetIsometry '' S ⊆ K := by
    rintro _ ⟨u, hu, rfl⟩ j -
    exact subset_closure ⟨u, hu, rfl⟩
  have htb_S : TotallyBounded S :=
    (totallyBounded_image_iff jetIsometry.isometry.isUniformInducing).mp
      (hK_comp.totallyBounded.subset hsub)
  exact htb_S.closure.isCompact_of_isClosed isClosed_closure

end ArzelaAscoli

/-! ### Infinite-dimensionality, quadratic norm benchmark, and $C^1$ regularity counterexample -/

section Witnesses

/-- On any nondegenerate interval `a < b`, the real normed space `ContDiffIcc k a b ℝ` is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_contDiffIcc {k : ℕ} {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℝ (ContDiffIcc k a b ℝ) := by
  intro hfin
  let fam : ℕ → ContDiffIcc k a b ℝ :=
    fun n ↦ ofContDiffOn (fun t : ℝ ↦ t ^ n) (contDiffOn_id.pow n)
  have hsum_apply (c : ℕ → ℝ) (x : Set.Icc a b) (s : Finset ℕ) :
      (∑ n ∈ s, c n • fam n) x = ∑ n ∈ s, c n * x.val ^ n := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons m s' hm ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply, ih]
      simp [fam, smul_eq_mul]
  have hli : LinearIndependent ℝ fam := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    let p : Polynomial ℝ := ∑ n ∈ s, Polynomial.C (c n) * Polynomial.X ^ n
    have hroot : Set.Icc a b ⊆ {t : ℝ | p.IsRoot t} := by
      intro t ht
      have heval := congr_arg (fun u : ContDiffIcc k a b ℝ ↦ u ⟨t, ht⟩) hsum
      rw [hsum_apply, zero_apply] at heval
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, map_sum]
      simpa using heval
    have hinf : (Set.Icc a b).Infinite := Set.Icc_infinite hab
    have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p (hinf.mono hroot)
    have hcoeff : p.coeff i = 0 := by simp [hp0]
    simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi]
      using hcoeff
  have hlt : Cardinal.mk ℕ < Cardinal.aleph0 := hli.lt_aleph0_of_finiteDimensional
  simp at hlt

/-- Explicit norm benchmark: the quadratic map `t ↦ t ^ 2` on `[0, 1]` has norm `2` in
`ContDiffIcc 2 0 1 ℝ`. -/
theorem norm_ofContDiffOn_sq :
    ‖ofContDiffOn (k := 2) (a := 0) (b := 1) (fun t : ℝ ↦ t ^ 2) (contDiffOn_id.pow 2)‖ = 2 := by
  let u : ContDiffIcc 2 0 1 ℝ := ofContDiffOn (fun t : ℝ ↦ t ^ 2) (contDiffOn_id.pow 2)
  change ‖u‖ = 2
  let J : ℕ → ℝ → ℝ := fun m t ↦
    match m with
    | 0 => t ^ 2
    | 1 => 2 * t
    | 2 => 2
    | _ + 3 => 0
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hc : ∀ m ≤ 2, ContinuousOn (J m) (Set.Icc 0 1) := by
    rintro (_ | _ | _ | m) hm
    · exact (continuous_pow 2).continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
    · exact continuousOn_const
    · omega
  have hd : ∀ m < 2, ∀ t ∈ Set.Ioo 0 1, HasDerivAt (J m) (J (m + 1) t) t := by
    rintro (_ | _ | m) hm t _
    · convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
      · ext s
        simp [J, sq]
      · simp [J]
        ring
    · simpa [J] using (hasDerivAt_id' t).const_mul (2 : ℝ)
    · omega
  have hu_eq : u = ofJet hab hc hd := by
    ext x
    simp [u, J]
  refine le_antisymm ?_ ?_
  · rw [hu_eq, norm_two_eq_max]
    refine max_le (max_le ?_ ?_) ?_
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      rw [ofJet_derivMap_apply]
      change |x.val ^ 2| ≤ 2
      rw [abs_of_nonneg (sq_nonneg x.val)]
      nlinarith [x.property.1, x.property.2]
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      rw [ofJet_derivMap_apply]
      change |2 * x.val| ≤ 2
      rw [abs_of_nonneg (by linarith [x.property.1])]
      linarith [x.property.2]
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      rw [ofJet_derivMap_apply]
      change |(2 : ℝ)| ≤ 2
      norm_num
  · have hx0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h2 : (2 : ℝ) = ‖(ofJet hab hc hd).derivMap 2 ⟨0, hx0⟩‖ := by
      rw [ofJet_derivMap_apply]
      norm_num [J]
    rw [hu_eq, h2]
    exact norm_derivMap_apply_le _ 2 ⟨0, hx0⟩

/-- Failure of $C^1([-1, 1], \mathbb{R})$ regularity for $t \mapsto |t|$: there is no element of
`ContDiffIcc 1 (-1) 1 ℝ` agreeing with `|·|` on `[-1, 1]`. -/
theorem not_exists_contDiffIcc_one_abs :
    ¬ ∃ u : ContDiffIcc 1 (-1) 1 ℝ, ∀ x : Set.Icc (-1 : ℝ) 1, u x = |x.val| := by
  rintro ⟨u, hu⟩
  have hnhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hdiff : DifferentiableAt ℝ u.extend 0 :=
    (u.contDiffOn_extend.contDiffAt hnhds).differentiableAt one_ne_zero
  have hev : u.extend =ᶠ[𝓝 (0 : ℝ)] abs := by
    filter_upwards [hnhds] with t ht
    rw [u.extend_of_mem ht, hu ⟨t, ht⟩]
  have hd_abs : HasDerivAt abs (deriv u.extend 0) 0 :=
    hdiff.hasDerivAt.congr_of_eventuallyEq hev.symm
  have hd_right : HasDerivWithinAt abs (1 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ) := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).congr (fun t ht ↦ ?_) (by simp)
    exact abs_of_nonneg ht
  have hd_left : HasDerivWithinAt abs (-1 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ) := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Set.Iic (0 : ℝ))).neg.congr (fun t ht ↦ ?_) (by simp)
    exact abs_of_nonpos ht
  have h1 : deriv u.extend 0 = 1 :=
    (uniqueDiffOn_Ici (0 : ℝ) (0 : ℝ) le_rfl).eq_deriv _ hd_abs.hasDerivWithinAt hd_right
  have hm1 : deriv u.extend 0 = -1 :=
    (uniqueDiffOn_Iic (0 : ℝ) (0 : ℝ) le_rfl).eq_deriv _ hd_abs.hasDerivWithinAt hd_left
  linarith

end Witnesses

end ContDiffIcc
