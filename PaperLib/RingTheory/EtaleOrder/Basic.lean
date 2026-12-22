module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.IntegralOrder.LeftOrder

import TauCeti.RingTheory.Etale.Idempotent

/-!
# Étale Orders, Overorders, Regular Fractional Ideals, and Left Orders

This module develops orders in commutative étale algebras, bounded lattices of overorders,
submodule quotients, regular fractional ideals, and left-order bridges to `TauCeti`:

- Orders `S.IsEtaleOrder Z K` in a commutative étale `K`-algebra `A`, equivalence with
  `TauCeti.IntegralOrder.IsOrder K S ∧ Algebra.Etale K A` (`Subalgebra.isEtaleOrder_iff_isOrder`),
  integral-closure containment, finite-join and Noetherian intermediate-subalgebra closure, and
  invariance under `K`-algebra isomorphisms.
- Overorders `S.IsOverorder O_E R` (`S ≤ R ∧ R ≤ O_E`) over general algebras, closure under binary
  and nonempty indexed meets and joins, transport along algebra isomorphisms, and étale-order
  inheritance over Noetherian base rings (`Subalgebra.IsOverorder.isEtaleOrder`).
- Concrete split-quadratic orders `Subalgebra.splitQuadraticOrder m` inside `ℚ × ℚ`, forming the
  strict chain `⊥ < S₄ < S₂ < S₁ < ⊤` with nontrivial positive and negative separation witnesses.
- Pointwise submodule quotient identities (`I / J`), regular fractional ideals
  `Submodule.IsRegularFractionalIdeal`, and bridges to `Submodule.leftOrder` identifying the
  underlying submodule of `I.leftOrder` with `I / I`, equipping `M` with its canonical
  `M.leftOrder`-module structure, and establishing that the left order of a `Z`-lattice in a
  commutative étale `K`-algebra is an étale order (`Submodule.leftOrder_isEtaleOrder`).

## Main declarations

- `Subalgebra.IsEtaleOrder`, `Subalgebra.isEtaleOrder_iff_isOrder`,
  `Subalgebra.IsEtaleOrder.isOrder`, `TauCeti.IntegralOrder.IsOrder.isEtaleOrder`: orders in
  commutative étale algebras and direct bridges to `TauCeti.IntegralOrder.IsOrder`.
- `Subalgebra.IsOverorder`, `Subalgebra.IsOverorder.isEtaleOrder`: bounded overorders `S ≤ R ≤ O_E`
  and Noetherian étale-order closure.
- `Subalgebra.splitQuadraticOrder`, `Subalgebra.isEtaleOrder_splitQuadraticOrder`,
  `Subalgebra.not_isEtaleOrder_splitQuadraticOrder_zero`: split-quadratic orders in `ℚ × ℚ` and
  nontrivial separation witnesses.
- `Submodule.IsRegularFractionalIdeal`, `Submodule.IsRegularFractionalIdeal.mul`,
  `Submodule.IsRegularFractionalIdeal.div`: regular fractional ideals closed under products and
  submodule quotients.
- `Submodule.toSubmodule_leftOrder`, `Submodule.instModuleLeftOrder`,
  `Submodule.leftOrder_isEtaleOrder`: left-order submodule quotient identity, canonical left-module
  action, and étale-order theorem for lattices.

## Source correspondence

- `sec:etale_order_and_left_order`: module overview of étale orders, overorders, regular fractional
  ideals, and left orders.
- `def:etale_order_and_fractional_ideal`: `Subalgebra.IsEtaleOrder`, `Subalgebra.isEtaleOrder_iff`,
  `Subalgebra.isEtaleOrder_iff_isOrder`, `Subalgebra.IsEtaleOrder.isOrder`,
  `TauCeti.IntegralOrder.IsOrder.isEtaleOrder`, `Subalgebra.IsOverorder`,
  `Subalgebra.isOverorder_def`, `Subalgebra.isOverorder_iff`, `Subalgebra.IsOverorder.left_le`,
  `Subalgebra.IsOverorder.le_right`, `Subalgebra.splitQuadraticOrder`,
  `Subalgebra.splitQuadraticOrder_def`, `Subalgebra.mem_splitQuadraticOrder_iff`,
  `Submodule.IsRegularFractionalIdeal`, `Submodule.isRegularFractionalIdeal_def`,
  `Submodule.isRegularFractionalIdeal_iff`, `Submodule.IsRegularFractionalIdeal.exists_unit_mem`,
  `Submodule.IsRegularFractionalIdeal.exists_unit_mul_mem_one`.
- `rem:etale_order_vs_domain_fractional_ideals`: contextual remark motivating unit-multiplier
  regular fractional ideals in non-domain étale algebras such as `ℚ × ℚ`
  (`Subalgebra.splitQuadraticOrder`, `Submodule.IsRegularFractionalIdeal`).
- `prop:etale_order_and_overorder_closure`: `Subalgebra.IsEtaleOrder.top`,
  `Subalgebra.IsEtaleOrder.le_integralClosure`, `Subalgebra.IsEtaleOrder.sup`,
  `Subalgebra.IsEtaleOrder.of_le_of_le`, `Subalgebra.IsEtaleOrder.map_algEquiv`,
  `Subalgebra.isEtaleOrder_map_algEquiv_iff`, `Subalgebra.IsOverorder.left_of_le`,
  `Subalgebra.IsOverorder.right_of_le`, `Subalgebra.IsOverorder.inf`,
  `Subalgebra.IsOverorder.sup`, `Subalgebra.IsOverorder.iInf`, `Subalgebra.IsOverorder.iSup`,
  `Subalgebra.IsOverorder.map_algEquiv`, `Subalgebra.isOverorder_map_algEquiv_iff`,
  `Subalgebra.IsOverorder.isEtaleOrder`, `Subalgebra.not_top_le_bot_int_rat`,
  `Subalgebra.isOverorder_bot_of_bot_top`, `Subalgebra.not_isOverorder_bot_of_top_top`,
  `Subalgebra.splitQuadraticOrder_le_of_dvd`, `Subalgebra.bot_lt_splitQuadraticOrder_four`,
  `Subalgebra.splitQuadraticOrder_four_lt_two`, `Subalgebra.splitQuadraticOrder_two_lt_one`,
  `Subalgebra.splitQuadraticOrder_one_lt_top`, `Subalgebra.isOverorder_splitQuadraticOrder_two`,
  `Subalgebra.toSubmodule_splitQuadraticOrder`, `Subalgebra.instModuleFiniteSplitQuadraticOrder`,
  `Subalgebra.span_splitQuadraticOrder_eq_top`, `Subalgebra.isEtaleOrder_splitQuadraticOrder`,
  `Subalgebra.not_isEtaleOrder_splitQuadraticOrder_zero`,
  `Subalgebra.not_isEtaleOrder_bot_int_rat_prod`.
- `lem:submodule_quotient_and_left_order`: `Submodule.div_mul_le`, `Submodule.mul_div_le`,
  `Submodule.div_mul_div_le`, `Submodule.div_mul_div_le_mul_div_mul`, `Submodule.div_one`,
  `Submodule.div_div`, `Submodule.one_mem_div_self`, `Submodule.one_le_div_self`,
  `Submodule.div_self_mul_eq`, `Submodule.div_self_mul_self`, `Submodule.div_div_self`,
  `Submodule.isRegularFractionalIdeal_one`, `Submodule.IsRegularFractionalIdeal.mul`,
  `Submodule.IsRegularFractionalIdeal.div`, `Submodule.span_singleton_two_rat_ne_one`,
  `Submodule.isRegularFractionalIdeal_span_singleton_two_rat`,
  `Submodule.not_isRegularFractionalIdeal_bot`, `Submodule.toSubmodule_leftOrder`,
  `Submodule.instModuleLeftOrder`, `Submodule.coe_leftOrder_smul`,
  `Submodule.leftOrder_isEtaleOrder`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Subalgebra

/-- Let $Z$, $K$, and $A$ be commutative rings forming a scalar tower $Z \to K \to A$. A
$Z$-subalgebra $S \subseteq A$ is a $Z$-order in the étale $K$-algebra $A$ if $S$ is finitely
generated as a $Z$-module, $S$ spans $A$ over $K$, and $A$ is étale over $K$. -/
class IsEtaleOrder (Z K : Type*) {A : Type*} [CommRing Z] [CommRing K] [CommRing A]
    [Algebra Z K] [Algebra Z A] [Algebra K A] [IsScalarTower Z K A]
    (S : Subalgebra Z A) : Prop where
  /-- The subalgebra $S$ is finitely generated as a $Z$-module. -/
  finite : Module.Finite Z S := by infer_instance
  /-- The $K$-linear span of $S$ in $A$ equals the whole ambient algebra $A$. -/
  span_eq_top : Submodule.span K (S : Set A) = ⊤
  /-- The ambient algebra $A$ is étale over $K$. -/
  etale : Algebra.Etale K A := by infer_instance

attribute [instance] Subalgebra.IsEtaleOrder.finite Subalgebra.IsEtaleOrder.etale

section EtaleOrder

variable (Z K : Type*) {A : Type*} [CommRing Z] [CommRing K] [CommRing A]
  [Algebra Z K] [Algebra Z A] [Algebra K A] [IsScalarTower Z K A]

/-- Unfolding characterization of `Subalgebra.IsEtaleOrder`. -/
@[simp, grind =]
lemma isEtaleOrder_iff (S : Subalgebra Z A) :
    S.IsEtaleOrder Z K ↔
      Module.Finite Z S ∧ Submodule.span K (S : Set A) = ⊤ ∧ Algebra.Etale K A :=
  ⟨fun h ↦ ⟨h.finite, h.span_eq_top, h.etale⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence between `Subalgebra.IsEtaleOrder` and `TauCeti.IntegralOrder.IsOrder` paired with
`Algebra.Etale`. -/
lemma isEtaleOrder_iff_isOrder (S : Subalgebra Z A) :
    S.IsEtaleOrder Z K ↔ TauCeti.IntegralOrder.IsOrder K S ∧ Algebra.Etale K A := by
  rw [isEtaleOrder_iff, TauCeti.IntegralOrder.isOrder_iff, and_assoc]

variable {Z K}

/-- Every étale $Z$-order $S \subseteq A$ over $K$ is a $Z$-order in $A$ over $K$. -/
lemma IsEtaleOrder.isOrder {S : Subalgebra Z A} (hS : S.IsEtaleOrder Z K) :
    TauCeti.IntegralOrder.IsOrder K S :=
  ((isEtaleOrder_iff_isOrder Z K S).mp hS).1

/-- Any $Z$-order $S \subseteq A$ in a commutative étale $K$-algebra $A$ is an étale $Z$-order. -/
lemma _root_.TauCeti.IntegralOrder.IsOrder.isEtaleOrder {S : Subalgebra Z A}
    (hS : TauCeti.IntegralOrder.IsOrder K S) [Algebra.Etale K A] : S.IsEtaleOrder Z K :=
  (isEtaleOrder_iff_isOrder Z K S).mpr ⟨hS, inferInstance⟩

/-- Every $Z$-order $S \subseteq A$ in a commutative étale $K$-algebra $A$ lies in the integral
closure of $Z$ in $A$. -/
lemma IsEtaleOrder.le_integralClosure {S : Subalgebra Z A} (hS : S.IsEtaleOrder Z K) :
    S ≤ integralClosure Z A :=
  hS.isOrder.le_integralClosure

/-- The join (compositum) $S_1 \sqcup S_2$ of two $Z$-orders in a commutative étale $K$-algebra $A$
is again a $Z$-order in $A$. -/
lemma IsEtaleOrder.sup {S₁ S₂ : Subalgebra Z A}
    (h₁ : S₁.IsEtaleOrder Z K) (h₂ : S₂.IsEtaleOrder Z K) : (S₁ ⊔ S₂).IsEtaleOrder Z K where
  finite := by
    have : Module.Finite Z S₁ := h₁.finite
    have : Module.Finite Z S₂ := h₂.finite
    have : Algebra.IsIntegral Z ↥(S₁ ⊔ S₂) :=
      le_integralClosure_iff_isIntegral.mp (sup_le h₁.le_integralClosure h₂.le_integralClosure)
    have hfg₁ : S₁.FG := (Subalgebra.fg_top S₁).mp Algebra.FiniteType.out
    have hfg₂ : S₂.FG := (Subalgebra.fg_top S₂).mp Algebra.FiniteType.out
    have : Algebra.FiniteType Z ↥(S₁ ⊔ S₂) := ⟨(Subalgebra.fg_top (S₁ ⊔ S₂)).mpr (hfg₁.sup hfg₂)⟩
    exact Algebra.IsIntegral.finite
  span_eq_top := top_unique (h₁.span_eq_top ▸ Submodule.span_mono (le_sup_left : S₁ ≤ S₁ ⊔ S₂))
  etale := h₁.etale

/-- Over a Noetherian commutative ring $Z$, any intermediate $Z$-subalgebra $S \le T \le O_A$
between two $Z$-orders in a commutative étale $K$-algebra $A$ is a $Z$-order in $A$. -/
lemma IsEtaleOrder.of_le_of_le [IsNoetherianRing Z] {S T O_A : Subalgebra Z A}
    (hS : S.IsEtaleOrder Z K) (hO : O_A.IsEtaleOrder Z K) (hST : S ≤ T) (hTO : T ≤ O_A) :
    T.IsEtaleOrder Z K where
  finite :=
    have : Module.Finite Z O_A := hO.finite
    Module.Finite.of_injective (Subalgebra.inclusion hTO).toLinearMap
      (Subalgebra.inclusion_injective hTO)
  span_eq_top := top_unique (hS.span_eq_top ▸ Submodule.span_mono hST)
  etale := hS.etale

/-- Transporting a $Z$-order $S \subseteq A$ along a $K$-algebra isomorphism $e : A \simeq_K B$
yields a $Z$-order in $B$. -/
lemma IsEtaleOrder.map_algEquiv {B : Type*} [CommRing B] [Algebra Z B] [Algebra K B]
    [IsScalarTower Z K B] (e : A ≃ₐ[K] B) {S : Subalgebra Z A} (hS : S.IsEtaleOrder Z K) :
    (S.map (e.restrictScalars Z).toAlgHom).IsEtaleOrder Z K where
  finite := by
    have : Module.Finite Z S := hS.finite
    exact Module.Finite.equiv ((e.restrictScalars Z).subalgebraMap S).toLinearEquiv
  span_eq_top := by
    have himg : ((S.map (e.restrictScalars Z).toAlgHom : Subalgebra Z B) : Set B) =
        e.toLinearMap '' (S : Set A) := by ext x; simp
    rw [himg, ← LinearMap.map_span, hS.span_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  etale :=
    have : Algebra.Etale K A := hS.etale
    Algebra.Etale.of_equiv e

/-- Equivalence invariance of `Subalgebra.IsEtaleOrder` along $e : A \simeq_K B$. -/
lemma isEtaleOrder_map_algEquiv_iff {B : Type*} [CommRing B] [Algebra Z B] [Algebra K B]
    [IsScalarTower Z K B] (e : A ≃ₐ[K] B) (S : Subalgebra Z A) :
    (S.map (e.restrictScalars Z).toAlgHom).IsEtaleOrder Z K ↔ S.IsEtaleOrder Z K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_algEquiv e⟩
  have hmap : (S.map (e.restrictScalars Z).toAlgHom).map
      (e.symm.restrictScalars Z).toAlgHom = S := by ext x; simp
  exact hmap ▸ h.map_algEquiv e.symm

end EtaleOrder

/-- For any finite étale $K$-algebra $A$ over a commutative ring $K$, the top subalgebra
$\top \subseteq A$ is a $K$-order in $A$. -/
lemma IsEtaleOrder.top (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [Algebra.Etale K A] : (⊤ : Subalgebra K A).IsEtaleOrder K K where
  finite := Module.Finite.equiv Submodule.topEquiv.symm
  span_eq_top := by rw [Algebra.coe_top, Submodule.span_univ]
  etale := inferInstance

section Overorder

variable {Z E : Type*} [CommSemiring Z] [Semiring E] [Algebra Z E]

/-- Let $Z$ be a commutative semiring, $E$ a $Z$-algebra, and $S, O_E \subseteq E$ $Z$-subalgebras.
A $Z$-subalgebra $R \subseteq E$ is an overorder of $S$ within $O_E$ if $S \le R \le O_E$. -/
def IsOverorder (S O_E R : Subalgebra Z E) : Prop := S ≤ R ∧ R ≤ O_E

/-- Definitional equality for `Subalgebra.IsOverorder`. -/
lemma isOverorder_def (S O_E R : Subalgebra Z E) :
    S.IsOverorder O_E R = (S ≤ R ∧ R ≤ O_E) := rfl

/-- Unfolding characterization of `Subalgebra.IsOverorder`. -/
@[simp, grind =]
lemma isOverorder_iff (S O_E R : Subalgebra Z E) :
    S.IsOverorder O_E R ↔ S ≤ R ∧ R ≤ O_E := Iff.rfl

/-- An overorder $R$ of $S$ within $O_E$ contains $S$. -/
lemma IsOverorder.left_le {S O_E R : Subalgebra Z E} (hR : S.IsOverorder O_E R) : S ≤ R := hR.1

/-- An overorder $R$ of $S$ within $O_E$ is contained in $O_E$. -/
lemma IsOverorder.le_right {S O_E R : Subalgebra Z E} (hR : S.IsOverorder O_E R) : R ≤ O_E := hR.2

/-- Whenever $S \le O_E$, the lower subalgebra $S$ is an overorder of $S$ within $O_E$. -/
lemma IsOverorder.left_of_le {S O_E : Subalgebra Z E} (hSO : S ≤ O_E) : S.IsOverorder O_E S :=
  ⟨le_rfl, hSO⟩

/-- Whenever $S \le O_E$, the upper subalgebra $O_E$ is an overorder of $S$ within $O_E$. -/
lemma IsOverorder.right_of_le {S O_E : Subalgebra Z E} (hSO : S ≤ O_E) : S.IsOverorder O_E O_E :=
  ⟨hSO, le_rfl⟩

/-- Binary intersection of overorders of $S$ within $O_E$ is an overorder of $S$ within $O_E$. -/
lemma IsOverorder.inf {S O_E R₁ R₂ : Subalgebra Z E}
    (hR₁ : S.IsOverorder O_E R₁) (hR₂ : S.IsOverorder O_E R₂) : S.IsOverorder O_E (R₁ ⊓ R₂) :=
  ⟨le_inf hR₁.1 hR₂.1, inf_le_of_left_le hR₁.2⟩

/-- Binary join of overorders of $S$ within $O_E$ is an overorder of $S$ within $O_E$. -/
lemma IsOverorder.sup {S O_E R₁ R₂ : Subalgebra Z E}
    (hR₁ : S.IsOverorder O_E R₁) (hR₂ : S.IsOverorder O_E R₂) : S.IsOverorder O_E (R₁ ⊔ R₂) :=
  ⟨le_sup_of_le_left hR₁.1, sup_le hR₁.2 hR₂.2⟩

/-- Indexed intersection of a nonempty family of overorders of $S$ within $O_E$ is an overorder. -/
lemma IsOverorder.iInf {S O_E : Subalgebra Z E} {ι : Type*} [Nonempty ι]
    {R : ι → Subalgebra Z E} (hR : ∀ i, S.IsOverorder O_E (R i)) :
    S.IsOverorder O_E (⨅ i, R i) := by
  inhabit ι
  exact ⟨le_iInf fun i ↦ (hR i).1, iInf_le_of_le default (hR default).2⟩

/-- Indexed join of a nonempty family of overorders of $S$ within $O_E$ is an overorder. -/
lemma IsOverorder.iSup {S O_E : Subalgebra Z E} {ι : Type*} [Nonempty ι]
    {R : ι → Subalgebra Z E} (hR : ∀ i, S.IsOverorder O_E (R i)) :
    S.IsOverorder O_E (⨆ i, R i) := by
  inhabit ι
  exact ⟨le_iSup_of_le default (hR default).1, iSup_le fun i ↦ (hR i).2⟩

/-- Transporting an overorder along a $Z$-algebra isomorphism $e : E \simeq_Z F$. -/
lemma IsOverorder.map_algEquiv {F : Type*} [Semiring F] [Algebra Z F]
    (e : E ≃ₐ[Z] F) {S O_E R : Subalgebra Z E} (hR : S.IsOverorder O_E R) :
    (S.map e.toAlgHom).IsOverorder (O_E.map e.toAlgHom) (R.map e.toAlgHom) :=
  ⟨Subalgebra.map_mono hR.1, Subalgebra.map_mono hR.2⟩

/-- Equivalence invariance of `Subalgebra.IsOverorder` along $e : E \simeq_Z F$. -/
lemma isOverorder_map_algEquiv_iff {F : Type*} [Semiring F] [Algebra Z F]
    (e : E ≃ₐ[Z] F) (S O_E R : Subalgebra Z E) :
    (S.map e.toAlgHom).IsOverorder (O_E.map e.toAlgHom) (R.map e.toAlgHom) ↔
      S.IsOverorder O_E R := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_algEquiv e⟩
  have hS : (S.map e.toAlgHom).map e.symm.toAlgHom = S := by ext x; simp
  have hO : (O_E.map e.toAlgHom).map e.symm.toAlgHom = O_E := by ext x; simp
  have hR : (R.map e.toAlgHom).map e.symm.toAlgHom = R := by ext x; simp
  exact hS ▸ hO ▸ hR ▸ h.map_algEquiv e.symm

end Overorder

/-- Over a Noetherian commutative ring $Z$, every overorder $R$ of $S$ within $O_A$ between two
$Z$-orders in a commutative étale $K$-algebra $A$ is itself a $Z$-order in $A$. -/
lemma IsOverorder.isEtaleOrder {Z K A : Type*} [CommRing Z] [CommRing K] [CommRing A]
    [Algebra Z K] [Algebra Z A] [Algebra K A] [IsScalarTower Z K A] [IsNoetherianRing Z]
    {S O_A R : Subalgebra Z A} (hS : S.IsEtaleOrder Z K) (hO : O_A.IsEtaleOrder Z K)
    (hR : S.IsOverorder O_A R) : R.IsEtaleOrder Z K :=
  IsEtaleOrder.of_le_of_le hS hO hR.1 hR.2

section SplitQuadraticOrderWitness

/-- In $\mathbb{Q}$ as a $\mathbb{Z}$-algebra, $\top = \mathbb{Q}$ is not contained in
$\bot = \mathbb{Z}$. -/
lemma not_top_le_bot_int_rat : ¬ ((⊤ : Subalgebra ℤ ℚ) ≤ (⊥ : Subalgebra ℤ ℚ)) := by
  intro h
  rcases Algebra.mem_bot.mp (h (Algebra.mem_top (x := (1 / 2 : ℚ)))) with ⟨n, hn⟩
  have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
    have hn' : (n : ℚ) = 1 / 2 := hn
    rw [hn']; norm_num
  have h2int : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- In $\mathbb{Q}$ as a $\mathbb{Z}$-algebra, $\bot$ is an overorder of $\bot$ within $\top$. -/
lemma isOverorder_bot_of_bot_top : (⊥ : Subalgebra ℤ ℚ).IsOverorder ⊤ ⊥ := ⟨le_rfl, bot_le⟩

/-- In $\mathbb{Q}$ as a $\mathbb{Z}$-algebra, $\bot$ is not an overorder of $\top$ within
$\top$. -/
lemma not_isOverorder_bot_of_top_top : ¬ (⊤ : Subalgebra ℤ ℚ).IsOverorder ⊤ ⊥ :=
  fun h ↦ not_top_le_bot_int_rat h.1

/-- For $m \in \mathbb{N}$, the order
$S_m = \{(a, b) \in \mathbb{Z} \times \mathbb{Z} \mid m \mid a - b\} \subseteq
\mathbb{Q} \times \mathbb{Q}$ of conductor index $m$ in $\mathbb{Q} \times \mathbb{Q}$. -/
def splitQuadraticOrder (m : ℕ) : Subalgebra ℤ (ℚ × ℚ) where
  carrier := {x : ℚ × ℚ | ∃ a b : ℤ, x = (↑a, ↑b) ∧ ↑m ∣ a - b}
  mul_mem' {x y} hx hy := by
    rcases hx with ⟨a₁, b₁, rfl, c₁, hc₁⟩
    rcases hy with ⟨a₂, b₂, rfl, c₂, hc₂⟩
    refine ⟨a₁ * a₂, b₁ * b₂, by simp, c₁ * a₂ + b₁ * c₂, ?_⟩
    linear_combination a₂ * hc₁ + b₁ * hc₂
  one_mem' := ⟨1, 1, rfl, 0, by simp⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨a₁, b₁, rfl, c₁, hc₁⟩
    rcases hy with ⟨a₂, b₂, rfl, c₂, hc₂⟩
    refine ⟨a₁ + a₂, b₁ + b₂, by simp, c₁ + c₂, ?_⟩
    linear_combination hc₁ + hc₂
  zero_mem' := ⟨0, 0, rfl, 0, by simp⟩
  algebraMap_mem' n := ⟨n, n, rfl, 0, by simp⟩

/-- Carrier unfolding of `Subalgebra.splitQuadraticOrder`. -/
lemma splitQuadraticOrder_def (m : ℕ) :
    (splitQuadraticOrder m : Set (ℚ × ℚ)) =
      {x : ℚ × ℚ | ∃ a b : ℤ, x = (↑a, ↑b) ∧ ↑m ∣ a - b} := rfl

/-- Membership characterization for `Subalgebra.splitQuadraticOrder`. -/
@[simp, grind =]
lemma mem_splitQuadraticOrder_iff {m : ℕ} {x : ℚ × ℚ} :
    x ∈ splitQuadraticOrder m ↔ ∃ a b : ℤ, x = (↑a, ↑b) ∧ ↑m ∣ a - b := Iff.rfl

/-- If $n \mid m$, then the split-quadratic order $S_m$ is contained in $S_n$. -/
lemma splitQuadraticOrder_le_of_dvd {m n : ℕ} (h : n ∣ m) :
    splitQuadraticOrder m ≤ splitQuadraticOrder n := by
  rintro x ⟨a, b, rfl, hdvd⟩
  exact ⟨a, b, rfl, Int.dvd_trans (Int.natCast_dvd_natCast.mpr h) hdvd⟩

private lemma splitQuadraticOrder_lt_of_dvd_of_not_dvd {m n : ℕ} (hdvd : n ∣ m)
    (hndvd : ¬ (m : ℤ) ∣ (n : ℤ)) : splitQuadraticOrder m < splitQuadraticOrder n := by
  refine lt_of_le_of_ne (splitQuadraticOrder_le_of_dvd hdvd) fun h ↦ hndvd ?_
  have hmem : ((n : ℚ), (0 : ℚ)) ∈ splitQuadraticOrder m :=
    h.symm ▸ ⟨n, 0, by simp, 1, by ring⟩
  rcases hmem with ⟨a, b, hab, hd⟩
  have ha : a = n := Int.cast_injective (congr_arg Prod.fst hab.symm)
  have hb : b = 0 := Int.cast_injective (congr_arg Prod.snd hab.symm)
  simpa [ha, hb] using hd

/-- The order $S_4$ strictly contains $\bot \subseteq \mathbb{Q} \times \mathbb{Q}$. -/
lemma bot_lt_splitQuadraticOrder_four :
    (⊥ : Subalgebra ℤ (ℚ × ℚ)) < splitQuadraticOrder 4 := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : ((4 : ℚ), (0 : ℚ)) ∈ (⊥ : Subalgebra ℤ (ℚ × ℚ)) :=
    h.symm ▸ ⟨4, 0, by simp, 1, by ring⟩
  rcases Algebra.mem_bot.mp hmem with ⟨n, hn⟩
  have h1 : (n : ℚ) = 4 := congr_arg Prod.fst hn
  have h2 : (n : ℚ) = 0 := congr_arg Prod.snd hn
  linarith

/-- The split-quadratic order $S_4$ is strictly contained in $S_2$. -/
lemma splitQuadraticOrder_four_lt_two : splitQuadraticOrder 4 < splitQuadraticOrder 2 :=
  splitQuadraticOrder_lt_of_dvd_of_not_dvd ⟨2, rfl⟩ (by omega)

/-- The order $S_2$ is strictly contained in $S_1 = \mathbb{Z} \times \mathbb{Z}$. -/
lemma splitQuadraticOrder_two_lt_one : splitQuadraticOrder 2 < splitQuadraticOrder 1 :=
  splitQuadraticOrder_lt_of_dvd_of_not_dvd ⟨2, by ring⟩ (by omega)

/-- The maximal order $S_1 = \mathbb{Z} \times \mathbb{Z}$ is strictly contained in
$\top = \mathbb{Q} \times \mathbb{Q}$. -/
lemma splitQuadraticOrder_one_lt_top :
    splitQuadraticOrder 1 < (⊤ : Subalgebra ℤ (ℚ × ℚ)) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  rcases (h.symm ▸ (Algebra.mem_top (x := ((1 / 2 : ℚ), (0 : ℚ))))) with ⟨a, _, hab, _⟩
  have ha : (2 : ℚ) * (a : ℚ) = 1 := by
    have ha' : (a : ℚ) = 1 / 2 := congr_arg Prod.fst hab.symm
    rw [ha']; norm_num
  have haint : (2 * a : ℤ) = 1 := by exact_mod_cast ha
  omega

/-- In $\mathbb{Q} \times \mathbb{Q}$ over $\mathbb{Z}$, $S_2$ is an overorder of $S_4$ within
$S_1$, witnessing $\bot < S_4 < S_2 < S_1 < \top$. -/
lemma isOverorder_splitQuadraticOrder_two :
    (splitQuadraticOrder 4).IsOverorder (splitQuadraticOrder 1) (splitQuadraticOrder 2) :=
  ⟨splitQuadraticOrder_four_lt_two.le, splitQuadraticOrder_two_lt_one.le⟩

/-- The underlying $\mathbb{Z}$-submodule of $S_m$ is spanned by $(1, 1)$ and $(m, 0)$. -/
lemma toSubmodule_splitQuadraticOrder (m : ℕ) :
    (splitQuadraticOrder m).toSubmodule =
      Submodule.span ℤ ({(1, 1), ((m : ℚ), 0)} : Set (ℚ × ℚ)) := by
  apply le_antisymm
  · rintro x ⟨a, b, rfl, c, hc⟩
    have ha : (a : ℚ) = (b : ℚ) + c * (m : ℚ) := by
      have : a = b + m * c := by linear_combination hc
      push_cast [this]; ring
    have hx : ((a : ℚ), (b : ℚ)) = b • ((1 : ℚ), (1 : ℚ)) + c • ((m : ℚ), (0 : ℚ)) := by
      ext <;> simp [ha, zsmul_eq_mul]
    rw [hx]
    exact add_mem (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact ⟨1, 1, rfl, 0, by ring⟩
    · exact ⟨m, 0, by simp, 1, by ring⟩

/-- Every split-quadratic order $S_m \subseteq \mathbb{Q} \times \mathbb{Q}$ is finitely generated
as a $\mathbb{Z}$-module. -/
instance instModuleFiniteSplitQuadraticOrder (m : ℕ) :
    Module.Finite ℤ (splitQuadraticOrder m) := by
  refine (Module.Finite.iff_fg (N := (splitQuadraticOrder m).toSubmodule)).mpr ?_
  rw [toSubmodule_splitQuadraticOrder]
  exact ⟨{(1, 1), ((m : ℚ), 0)}, by simp⟩

/-- For $m \ne 0$, $S_m$ spans $\mathbb{Q} \times \mathbb{Q}$ over $\mathbb{Q}$. -/
lemma span_splitQuadraticOrder_eq_top {m : ℕ} (hm : m ≠ 0) :
    Submodule.span ℚ (splitQuadraticOrder m : Set (ℚ × ℚ)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨q₁, q₂⟩ _
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have he₁ : ((m : ℚ), (0 : ℚ)) ∈ splitQuadraticOrder m := ⟨m, 0, by simp, 1, by ring⟩
  have he₂ : ((0 : ℚ), (m : ℚ)) ∈ splitQuadraticOrder m := ⟨0, m, by simp, -1, by ring⟩
  have hq : (q₁, q₂) = (q₁ / m) • ((m : ℚ), (0 : ℚ)) + (q₂ / m) • ((0 : ℚ), (m : ℚ)) := by
    ext <;> simp [div_mul_cancel₀ _ hm0]
  rw [hq]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span he₁))
    (Submodule.smul_mem _ _ (Submodule.subset_span he₂))

/-- For every nonzero $m \in \mathbb{N}$, $S_m \subseteq \mathbb{Q} \times \mathbb{Q}$ is a
$\mathbb{Z}$-order in the étale $\mathbb{Q}$-algebra $\mathbb{Q} \times \mathbb{Q}$. -/
lemma isEtaleOrder_splitQuadraticOrder {m : ℕ} (hm : m ≠ 0) :
    (splitQuadraticOrder m).IsEtaleOrder ℤ ℚ where
  finite := inferInstance
  span_eq_top := span_splitQuadraticOrder_eq_top hm
  etale := inferInstance

/-- At $m = 0$, the diagonal subalgebra $S_0 \subseteq \mathbb{Q} \times \mathbb{Q}$ is not a
$\mathbb{Z}$-order in $\mathbb{Q} \times \mathbb{Q}$. -/
lemma not_isEtaleOrder_splitQuadraticOrder_zero :
    ¬ (splitQuadraticOrder 0).IsEtaleOrder ℤ ℚ := by
  rintro ⟨_, hspan, _⟩
  have hmem : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ (splitQuadraticOrder 0 : Set (ℚ × ℚ)) := by
    rw [hspan]; trivial
  have hle : Submodule.span ℚ (splitQuadraticOrder 0 : Set (ℚ × ℚ)) ≤
      LinearMap.range (Algebra.linearMap ℚ (ℚ × ℚ)) := by
    rw [Submodule.span_le]
    rintro x ⟨a, b, rfl, hdvd⟩
    exact ⟨a, by ext <;> simp [sub_eq_zero.mp (zero_dvd_iff.mp hdvd)]⟩
  rcases hle hmem with ⟨q, hq⟩
  have h1 : q = 1 := congr_arg Prod.fst hq
  have h2 : q = 0 := congr_arg Prod.snd hq
  linarith

/-- The bottom $\mathbb{Z}$-subalgebra $\bot \subseteq \mathbb{Q} \times \mathbb{Q}$ is not a
$\mathbb{Z}$-order in $\mathbb{Q} \times \mathbb{Q}$. -/
lemma not_isEtaleOrder_bot_int_rat_prod :
    ¬ (⊥ : Subalgebra ℤ (ℚ × ℚ)).IsEtaleOrder ℤ ℚ := by
  intro h
  apply not_isEtaleOrder_splitQuadraticOrder_zero
  have heq : (⊥ : Subalgebra ℤ (ℚ × ℚ)) = splitQuadraticOrder 0 := by
    refine le_antisymm bot_le ?_
    rintro x ⟨a, b, rfl, hdvd⟩
    exact Algebra.mem_bot.mpr ⟨a, by ext <;> simp [sub_eq_zero.mp (zero_dvd_iff.mp hdvd)]⟩
  rwa [← heq]

end SplitQuadraticOrderWitness

end Subalgebra

namespace Submodule

section QuotientAndRegularFractionalIdeal

variable {S A : Type*} [CommSemiring S] [CommSemiring A] [Algebra S A]

/-- Evaluation inclusion $(I / J) \cdot J \le I$ for submodule quotients. -/
lemma div_mul_le (I J : Submodule S A) : (I / J) * J ≤ I :=
  le_div_iff_mul_le.mp le_rfl

/-- Commuted evaluation inclusion $J \cdot (I / J) \le I$ for submodule quotients. -/
lemma mul_div_le (I J : Submodule S A) : J * (I / J) ≤ I := by
  rw [mul_comm]; exact div_mul_le I J

/-- Composition law for submodule quotients: $(I / J) \cdot (J / K) \le I / K$. -/
lemma div_mul_div_le (I J K : Submodule S A) : (I / J) * (J / K) ≤ I / K := by
  rw [le_div_iff_mul_le, mul_assoc]
  exact (_root_.mul_le_mul_right (div_mul_le J K) _).trans (div_mul_le I J)

/-- Product compatibility $(I_1 / I_2) \cdot (J_1 / J_2) \le (I_1 \cdot J_1) / (I_2 \cdot J_2)$. -/
lemma div_mul_div_le_mul_div_mul (I₁ I₂ J₁ J₂ : Submodule S A) :
    (I₁ / I₂) * (J₁ / J₂) ≤ (I₁ * J₁) / (I₂ * J₂) := by
  rw [le_div_iff_mul_le]
  calc
    (I₁ / I₂) * (J₁ / J₂) * (I₂ * J₂)
      = ((I₁ / I₂) * I₂) * ((J₁ / J₂) * J₂) := by
        simp only [mul_assoc, mul_left_comm (J₁ / J₂) I₂ J₂]
    _ ≤ I₁ * J₁ := _root_.mul_le_mul' (div_mul_le I₁ I₂) (div_mul_le J₁ J₂)

/-- Dividing an $S$-submodule $I \subseteq A$ by $1 = S \cdot 1_A$ yields $I$ itself. -/
@[simp, grind =]
protected lemma div_one (I : Submodule S A) : I / 1 = I := by
  refine le_antisymm (fun x hx ↦ ?_) (by rw [le_div_iff_mul_le, mul_one])
  simpa using hx 1 (mem_one.mpr ⟨1, map_one _⟩)

/-- Currying identity for submodule quotients: $(I / J) / K = I / (J \cdot K)$. -/
protected lemma div_div (I J K : Submodule S A) : (I / J) / K = I / (J * K) := by
  apply le_antisymm
  · rw [le_div_iff_mul_le, mul_comm J K, ← mul_assoc]
    exact (_root_.mul_le_mul_left (div_mul_le (I / J) K) _).trans (div_mul_le I J)
  · rw [le_div_iff_mul_le, le_div_iff_mul_le, mul_assoc, mul_comm K J]
    exact div_mul_le I (J * K)

/-- The multiplicative identity $1_A$ belongs to the self-quotient submodule $I / I$. -/
lemma one_mem_div_self (I : Submodule S A) : (1 : A) ∈ I / I := one_mem_div.mpr le_rfl

/-- The unit submodule $1 = S \cdot 1_A$ is contained in $I / I$. -/
lemma one_le_div_self (I : Submodule S A) : (1 : Submodule S A) ≤ I / I := by
  rw [le_div_iff_mul_le, one_mul]

/-- Exact action identity $(I / I) \cdot I = I$. -/
@[grind =]
lemma div_self_mul_eq (I : Submodule S A) : (I / I) * I = I :=
  le_antisymm (div_mul_le I I) <|
    (one_mul I).symm.trans_le (_root_.mul_le_mul_left (one_le_div_self I) _)

/-- Multiplicative idempotence $(I / I) \cdot (I / I) = I / I$. -/
@[grind =]
lemma div_self_mul_self (I : Submodule S A) : (I / I) * (I / I) = I / I :=
  le_antisymm (div_mul_div_le I I I) <|
    (one_mul (I / I)).symm.trans_le (_root_.mul_le_mul_left (one_le_div_self I) _)

/-- Dividing $I$ by its self-quotient submodule $I / I$ yields $I$ itself: $I / (I / I) = I$. -/
@[grind =]
lemma div_div_self (I : Submodule S A) : I / (I / I) = I := by
  refine le_antisymm (fun x hx ↦ by simpa using hx 1 (one_mem_div_self I)) ?_
  rw [le_div_iff_mul_le, mul_comm]
  exact div_mul_le I I

/-- An $S$-submodule $I \subseteq A$ of a commutative $S$-algebra $A$ is a regular fractional
$S$-ideal if $I$ contains a unit $a \in A^\times$ and a unit $b \in A^\times$ clears $I$ into
$1 = S \cdot 1_A \subseteq A$. -/
def IsRegularFractionalIdeal (I : Submodule S A) : Prop :=
  (∃ a : Aˣ, (a : A) ∈ I) ∧ ∃ b : Aˣ, ∀ x ∈ I, (b : A) * x ∈ (1 : Submodule S A)

/-- Definitional equality for `Submodule.IsRegularFractionalIdeal`. -/
lemma isRegularFractionalIdeal_def (I : Submodule S A) :
    I.IsRegularFractionalIdeal =
      ((∃ a : Aˣ, (a : A) ∈ I) ∧ ∃ b : Aˣ, ∀ x ∈ I, (b : A) * x ∈ (1 : Submodule S A)) := rfl

/-- Unfolding characterization of `Submodule.IsRegularFractionalIdeal`. -/
@[simp, grind =]
lemma isRegularFractionalIdeal_iff (I : Submodule S A) :
    I.IsRegularFractionalIdeal ↔
      (∃ a : Aˣ, (a : A) ∈ I) ∧ ∃ b : Aˣ, ∀ x ∈ I, (b : A) * x ∈ (1 : Submodule S A) := Iff.rfl

/-- A regular fractional $S$-ideal contains a unit of the ambient algebra $A$. -/
lemma IsRegularFractionalIdeal.exists_unit_mem {I : Submodule S A}
    (hI : I.IsRegularFractionalIdeal) : ∃ a : Aˣ, (a : A) ∈ I := hI.1

/-- A regular fractional $S$-ideal admits a unit denominator multiplier into $1 \subseteq A$. -/
lemma IsRegularFractionalIdeal.exists_unit_mul_mem_one {I : Submodule S A}
    (hI : I.IsRegularFractionalIdeal) :
    ∃ b : Aˣ, ∀ x ∈ I, (b : A) * x ∈ (1 : Submodule S A) := hI.2

/-- The unit $S$-submodule $1 = S \cdot 1_A \subseteq A$ is a regular fractional $S$-ideal. -/
lemma isRegularFractionalIdeal_one : (1 : Submodule S A).IsRegularFractionalIdeal :=
  ⟨⟨1, mem_one.mpr ⟨1, map_one _⟩⟩, ⟨1, fun x hx ↦ by simpa using hx⟩⟩

/-- The product of two regular fractional $S$-ideals in $A$ is a regular fractional $S$-ideal. -/
lemma IsRegularFractionalIdeal.mul {I J : Submodule S A}
    (hI : I.IsRegularFractionalIdeal) (hJ : J.IsRegularFractionalIdeal) :
    (I * J).IsRegularFractionalIdeal := by
  rcases hI with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
  rcases hJ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
  refine ⟨⟨a₁ * a₂, mul_mem_mul ha₁ ha₂⟩, ⟨b₁ * b₂, ?_⟩⟩
  rw [← mem_div_iff_forall_mul_mem]
  have hprod : ((b₁ * b₂ : Aˣ) : A) ∈ ((1 : Submodule S A) / I) * ((1 : Submodule S A) / J) := by
    rw [Units.val_mul]
    exact mul_mem_mul (mem_div_iff_forall_mul_mem.mpr hb₁) (mem_div_iff_forall_mul_mem.mpr hb₂)
  have hle := div_mul_div_le_mul_div_mul (1 : Submodule S A) I (1 : Submodule S A) J
  rw [one_mul] at hle
  exact hle hprod

/-- The submodule quotient of two regular fractional $S$-ideals is a regular fractional
$S$-ideal. -/
lemma IsRegularFractionalIdeal.div {I J : Submodule S A}
    (hI : I.IsRegularFractionalIdeal) (hJ : J.IsRegularFractionalIdeal) :
    (I / J).IsRegularFractionalIdeal := by
  rcases hI with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
  rcases hJ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
  refine ⟨⟨a₁ * b₂, mem_div_iff_forall_mul_mem.mpr fun y hy ↦ ?_⟩, ⟨b₁ * a₂, fun x hx ↦ ?_⟩⟩
  · have hmem := mul_mem_mul ha₁ (hb₂ y hy)
    rw [mul_one] at hmem
    simpa [Units.val_mul, mul_assoc] using hmem
  · have hmem := hb₁ (x * (a₂ : A)) (hx (a₂ : A) ha₂)
    have heq : ((b₁ * a₂ : Aˣ) : A) * x = (b₁ : A) * (x * (a₂ : A)) := by
      simp [Units.val_mul, mul_assoc, mul_comm x]
    rwa [heq]

/-- In any nontrivial commutative $S$-algebra $A$, $\bot$ is not a regular fractional $S$-ideal. -/
lemma not_isRegularFractionalIdeal_bot [Nontrivial A] :
    ¬ (⊥ : Submodule S A).IsRegularFractionalIdeal := by
  rintro ⟨⟨a, ha⟩, _⟩
  rw [mem_bot] at ha
  exact a.ne_zero ha

/-- In a commutative $S$-algebra $A$, the underlying $S$-submodule of `I.leftOrder` coincides with
the self-quotient submodule $I / I$. -/
@[simp, grind =]
theorem toSubmodule_leftOrder (I : Submodule S A) :
    Subalgebra.toSubmodule I.leftOrder = I / I := by
  ext x
  simp [mem_div_iff_forall_mul_mem]

end QuotientAndRegularFractionalIdeal

/-- Over $\mathbb{Z}$ inside $\mathbb{Q}$, $\mathbb{Z} \cdot 2$ is distinct from
$1 = \mathbb{Z} \cdot 1$. -/
lemma span_singleton_two_rat_ne_one :
    Submodule.span ℤ ({(2 : ℚ)} : Set ℚ) ≠ (1 : Submodule ℤ ℚ) := by
  intro h
  have hmem : (1 : ℚ) ∈ Submodule.span ℤ ({(2 : ℚ)} : Set ℚ) := by
    rw [h, one_eq_span]; exact subset_span (Set.mem_singleton 1)
  rcases mem_span_singleton.mp hmem with ⟨n, hn⟩
  rw [zsmul_eq_mul] at hn
  have h2 : (n * 2 : ℤ) = 1 := by exact_mod_cast hn
  omega

/-- Over $\mathbb{Z}$ inside $\mathbb{Q}$, $\mathbb{Z} \cdot 2 \ne 1$ is a regular fractional
$\mathbb{Z}$-ideal. -/
lemma isRegularFractionalIdeal_span_singleton_two_rat :
    (Submodule.span ℤ ({(2 : ℚ)} : Set ℚ)).IsRegularFractionalIdeal := by
  refine ⟨⟨Units.mk0 2 (by norm_num), subset_span (Set.mem_singleton (2 : ℚ))⟩,
    ⟨Units.mk0 (1 / 2) (by norm_num), fun x hx ↦ ?_⟩⟩
  rcases mem_span_singleton.mp hx with ⟨n, rfl⟩
  refine mem_one.mpr ⟨n, ?_⟩
  rw [zsmul_eq_mul, Units.val_mk0, Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one]
  ring

section LeftOrderModule

variable {S E : Type*} [CommSemiring S] [Semiring E] [Algebra S E]

/-- Any $S$-submodule $M \subseteq E$ of an $S$-algebra $E$ is canonically a left module over its
left order `M.leftOrder`. -/
instance instModuleLeftOrder (M : Submodule S E) : Module M.leftOrder M where
  smul r y := ⟨r.val * y.val, mem_leftOrder_iff.mp r.property y.val y.property⟩
  one_smul y := Subtype.ext (one_mul y.val)
  mul_smul r s y := Subtype.ext (mul_assoc r.val s.val y.val)
  smul_zero r := Subtype.ext (mul_zero r.val)
  smul_add r y z := Subtype.ext (mul_add r.val y.val z.val)
  add_smul r s y := Subtype.ext (add_mul r.val s.val y.val)
  zero_smul y := Subtype.ext (zero_mul y.val)

/-- Scalar multiplication on $M$ by `M.leftOrder` acts via left multiplication in $E$. -/
@[simp, grind =]
lemma coe_leftOrder_smul {M : Submodule S E} (r : M.leftOrder) (y : M) :
    (↑(r • y) : E) = ↑r * ↑y := rfl

end LeftOrderModule

section LeftOrderEtale

variable {Z K A : Type*} [CommRing Z] [IsNoetherianRing Z] [Field K] [CommRing A]
  [Algebra Z K] [IsFractionRing Z K] [Algebra K A] [Algebra Z A] [IsScalarTower Z K A]
  [Algebra.Etale K A]

/-- Over a Noetherian ring $Z$ with fraction field $K$, the left order `I.leftOrder` of a
full $Z$-lattice $I$ in a commutative étale $K$-algebra $A$ is a $Z$-order in $A$. -/
theorem leftOrder_isEtaleOrder (I : Submodule Z A) [I.IsFullLattice K] :
    I.leftOrder.IsEtaleOrder Z K :=
  (I.leftOrder_isOrder (F := K)).isEtaleOrder

end LeftOrderEtale

end Submodule
