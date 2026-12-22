module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.GroupTheory.DoubleCoset.PointStabilizer

/-!
# Double-Coset Product Splittings, Commensurability, Orbit Bijections, and 2-Transitivity

For subgroups $H$ and $K$ of a group $G$ and an element $a \in G$, this module establishes the
computable representative-independent embedding $H / (H \cap a K a^{-1}) \hookrightarrow G / K$,
representative-independence and injectivity of the left-coset family $i \mapsto (r(i) \cdot a) K$
for any coset-representative section $r$, the general section-parametrized and canonical product
bijections $(H / (H \cap a K a^{-1})) \times K \simeq H a K$, unconditional cardinality and
finiteness identities for single double cosets, symmetry of conjugate relative indices for
equicardinal finite subgroups, double-coset characterizations of subgroup commensurability and the
commensurator, bijections between double-coset quotients $K \backslash G / H$ and $K$-orbit spaces
on cosets and transitive $G$-sets, maximality (`IsCoatom`) of subgroups having exactly two double
cosets (with a counterexample in $\mathbb{Z} / 3\mathbb{Z}$ to the converse), and the
Burnside–Wielandt characterization of $2$-pretransitive actions via double cosets of a point
stabilizer. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.DoubleCoset.leftCosetQuotientEmbedding`: computable canonical embedding
  $H / (H \cap a K a^{-1}) \hookrightarrow G / K$ sending $h (H \cap a K a^{-1})$ to $(h a) K$,
  with `PaperLib.DoubleCoset.leftCosetQuotientEmbedding_def` and
  `PaperLib.DoubleCoset.leftCosetQuotientEmbedding_mk`.
- `PaperLib.DoubleCoset.leftCosetQuotientEmbedding_eq_of_rep`,
  `PaperLib.DoubleCoset.leftCoset_quotient_mk_mul_injective_of_rep`,
  `PaperLib.DoubleCoset.leftCoset_rep_mul_eq_out`,
  `PaperLib.DoubleCoset.leftCoset_mul_injective_of_rep`,
  `PaperLib.DoubleCoset.leftCoset_out_mul_injective`: representative-independence and injectivity
  of the left-coset indexing maps into $G / K$ and on `Set G` for arbitrary coset-representative
  sections and for `Quotient.out`.
- `PaperLib.DoubleCoset.doubleCosetEquivQuotientProdOfRep`: section-parametrized equivalence
  $(H / (H \cap a K a^{-1})) \times K \simeq H a K$ sending $(i, k)$ to $(r(i) \cdot a) \cdot k$,
  with `PaperLib.DoubleCoset.doubleCosetEquivQuotientProdOfRep_def`,
  `PaperLib.DoubleCoset.coe_doubleCosetEquivQuotientProdOfRep_apply`,
  `PaperLib.DoubleCoset.doubleCosetEquivQuotientProdOfRep_symm_mk`, and
  `PaperLib.DoubleCoset.mul_coe_doubleCosetEquivQuotientProdOfRep_symm_apply`.
- `PaperLib.DoubleCoset.doubleCosetEquivQuotientProd`: canonical equivalence
  $(H / (H \cap a K a^{-1})) \times K \simeq H a K$ via `Quotient.out`, with
  `PaperLib.DoubleCoset.doubleCosetEquivQuotientProd_def`,
  `PaperLib.DoubleCoset.coe_doubleCosetEquivQuotientProd_apply`,
  `PaperLib.DoubleCoset.doubleCosetEquivQuotientProd_symm_mk`, and
  `PaperLib.DoubleCoset.mul_coe_doubleCosetEquivQuotientProd_symm_apply`.
- `PaperLib.DoubleCoset.card_doubleCoset_eq_relIndex_mul_card`: unconditional cardinality identity
  $|H a K| = [H : H \cap a K a^{-1}] \cdot |K|$.
- `PaperLib.DoubleCoset.finite_doubleCoset_iff`: a double coset $H a K$ is finite if and only if
  both $H$ and $K$ are finite.
- `PaperLib.DoubleCoset.relIndex_conj_eq_relIndex_conj_inv_of_card_eq`,
  `PaperLib.DoubleCoset.relIndex_conj_self_eq_inv`: equality of left and right relative indices
  for finite subgroups of equal cardinality.
- `PaperLib.DoubleCoset.finite_leftDecomp_iff`, `PaperLib.DoubleCoset.finite_rightDecomp_iff`,
  `PaperLib.DoubleCoset.commensurable_conj_iff_finite_decompositions`,
  `PaperLib.DoubleCoset.mem_commensurator_iff_finite_decompositions`: characterizations of finite
  relative index, commensurability of $H$ with $g K g^{-1}$, and membership in the commensurator
  of $H$ via finiteness of the left- and right-coset decomposition quotients.
- `PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit`: equivalence
  $K \backslash G / H \simeq K \backslash (G / H)$, with
  `PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit_def`,
  `PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit_mk`, and
  `PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit_symm_mk`.
- `PaperLib.DoubleCoset.quotientStabilizerEquivOrbit`: equivalence
  $K \backslash G / G_{x_0} \simeq K \backslash X$ for a pretransitive $G$-action on $X$, with
  `PaperLib.DoubleCoset.quotientStabilizerEquivOrbit_def`,
  `PaperLib.DoubleCoset.quotientStabilizerEquivOrbit_mk`, and
  `PaperLib.DoubleCoset.quotientStabilizerEquivOrbit_symm_mk_smul`.
- `PaperLib.DoubleCoset.card_quotient_self_eq_one_iff`,
  `PaperLib.DoubleCoset.card_quotient_self_eq_two_iff`,
  `PaperLib.DoubleCoset.isCoatom_of_card_quotient_self_eq_two`,
  `PaperLib.DoubleCoset.card_quotient_stabilizer_eq_two_iff_isMultiplyPretransitive`:
  classification of $|B \backslash G / B| \in \{1, 2\}$, maximality of two-double-coset
  subgroups (with counterexample in $\mathbb{Z} / 3\mathbb{Z}$), and the Burnside–Wielandt
  $2$-transitivity criterion (with example on $S_3$).

## References

* [A. Krieg, *Hecke algebras*][krieg1990] (1990), Memoirs of the American Mathematical Society
  87(435), x+158, Ch. I, doi:10.1090/memo/0435, MR1027069.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Sections 2–5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer New York, 1996, doi:10.1007/978-1-4612-0731-3, ISBN 978-1-4612-6885-7.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in
  Mathematics **80**, Springer New York, 1996, doi:10.1007/978-1-4419-8594-1,
  ISBN 978-1-4612-6443-9.
* Mathlib (`Mathlib.GroupTheory.DoubleCoset`, `Mathlib.GroupTheory.Commensurable`).
-/

public section

open DoubleCoset (doubleCoset mem_doubleCoset doubleCoset_inv Quotient mk rel_iff eq out_eq'
  left_bot_eq_left_quot)
open scoped Pointwise

namespace PaperLib.DoubleCoset

section QuotientProdEquiv

variable {G : Type*} [Group G]

/-- Canonical representative-independent embedding $H / (H \cap a K a^{-1}) \hookrightarrow G / K$
sending a coset class $h (H \cap a K a^{-1})$ to $(h a) K$. -/
def leftCosetQuotientEmbedding (H K : Subgroup G) (a : G) :
    (H ⧸ (MulAut.conj a • K).subgroupOf H) ↪ G ⧸ K where
  toFun i := Quotient.liftOn' i (fun h : H ↦ (((h : G) * a : G) : G ⧸ K)) fun h₁ h₂ hh ↦ by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, Subgroup.coe_mul,
      Subgroup.coe_inv] at hh
    exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hh)
  inj' i j hij := by
    induction i using QuotientGroup.induction_on with
    | H h₁ =>
      induction j using QuotientGroup.induction_on with
      | H h₂ =>
        change (((h₁ : G) * a : G) : G ⧸ K) = (((h₂ : G) * a : G) : G ⧸ K) at hij
        rw [QuotientGroup.eq] at hij
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, Subgroup.coe_mul,
          Subgroup.coe_inv]
        simpa [mul_assoc] using hij

/-- Definitional specification of `PaperLib.DoubleCoset.leftCosetQuotientEmbedding` via
`Quotient.liftOn'`. -/
theorem leftCosetQuotientEmbedding_def (H K : Subgroup G) (a : G)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) :
    leftCosetQuotientEmbedding H K a i =
      Quotient.liftOn' i (fun h : H ↦ (((h : G) * a : G) : G ⧸ K)) fun h₁ h₂ hh ↦ by
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, Subgroup.coe_mul,
          Subgroup.coe_inv] at hh
        exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hh) :=
  (rfl)

/-- On the coset class of $h \in H$, `PaperLib.DoubleCoset.leftCosetQuotientEmbedding` evaluates to
$(h a) K \in G / K$. -/
@[simp, grind =]
theorem leftCosetQuotientEmbedding_mk (H K : Subgroup G) (a : G) (h : H) :
    leftCosetQuotientEmbedding H K a (h : H ⧸ (MulAut.conj a • K).subgroupOf H) =
      (((h : G) * a : G) : G ⧸ K) :=
  (rfl)

/-- Representative-independence into $G / K$: for any coset-representative section $r$ of
$H \to H / (H \cap a K a^{-1})$, the class $((r(i) \cdot a) : G / K)$ agrees with
`PaperLib.DoubleCoset.leftCosetQuotientEmbedding H K a i`. -/
theorem leftCosetQuotientEmbedding_eq_of_rep (H K : Subgroup G) (a : G)
    {r : H ⧸ (MulAut.conj a • K).subgroupOf H → H}
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) :
    (((r i : G) * a : G) : G ⧸ K) = leftCosetQuotientEmbedding H K a i := by
  rw [← leftCosetQuotientEmbedding_mk H K a (r i), hr i]

/-- For any coset-representative section $r$ of $H \to H / (H \cap a K a^{-1})$, the map
$i \mapsto ((r(i) \cdot a) : G / K)$ into $G / K$ is injective. -/
theorem leftCoset_quotient_mk_mul_injective_of_rep (H K : Subgroup G) (a : G)
    {r : H ⧸ (MulAut.conj a • K).subgroupOf H → H}
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i) :
    Function.Injective (fun i ↦ (((r i : G) * a : G) : G ⧸ K)) := by
  have heq : (fun i ↦ (((r i : G) * a : G) : G ⧸ K)) = leftCosetQuotientEmbedding H K a :=
    funext (leftCosetQuotientEmbedding_eq_of_rep H K a hr)
  rw [heq]
  exact (leftCosetQuotientEmbedding H K a).injective

/-- Representative-independence of the set-level left coset: for any coset-representative section
$r$ of $H \to H / (H \cap a K a^{-1})$, the left coset $(r(i) \cdot a) K$ agrees with
$(i.\mathrm{out} \cdot a) K$. -/
theorem leftCoset_rep_mul_eq_out (H K : Subgroup G) (a : G)
    {r : H ⧸ (MulAut.conj a • K).subgroupOf H → H}
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) :
    ((r i : G) * a) • (K : Set G) = ((i.out : G) * a) • (K : Set G) := by
  rw [leftCoset_eq_iff, ← QuotientGroup.eq]
  exact (leftCosetQuotientEmbedding_eq_of_rep H K a hr i).trans
    (leftCosetQuotientEmbedding_eq_of_rep H K a QuotientGroup.out_eq' i).symm

/-- For any coset-representative section $r$ of $H \to H / (H \cap a K a^{-1})$, distinct coset
classes determine distinct left cosets $(r(i) \cdot a) K$ inside $H a K$. -/
theorem leftCoset_mul_injective_of_rep (H K : Subgroup G) (a : G)
    {r : H ⧸ (MulAut.conj a • K).subgroupOf H → H}
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i) :
    Function.Injective (fun i ↦ ((r i : G) * a) • (K : Set G)) := by
  intro i j hij
  rw [leftCoset_eq_iff, ← QuotientGroup.eq] at hij
  exact leftCoset_quotient_mk_mul_injective_of_rep H K a hr hij

/-- Distinct coset classes in $H / (H \cap a K a^{-1})$ determine distinct left cosets
$(i.\mathrm{out} \cdot a) K$ inside $H a K$. -/
theorem leftCoset_out_mul_injective (H K : Subgroup G) (a : G) :
    Function.Injective
      (fun i : H ⧸ (MulAut.conj a • K).subgroupOf H ↦ ((i.out : G) * a) • (K : Set G)) :=
  leftCoset_mul_injective_of_rep H K a QuotientGroup.out_eq'

private def doubleCosetQuotientProdOfRepFun (H K : Subgroup G) (a : G)
    (r : H ⧸ (MulAut.conj a • K).subgroupOf H → H)
    (p : (H ⧸ (MulAut.conj a • K).subgroupOf H) × K) : doubleCoset a (H : Set G) K :=
  ⟨(r p.1 : G) * a * (p.2 : G), mem_doubleCoset.mpr ⟨r p.1, (r p.1).property, p.2, p.2.property,
    rfl⟩⟩

private lemma doubleCosetQuotientProdOfRepFun_bijective (H K : Subgroup G) (a : G)
    (r : H ⧸ (MulAut.conj a • K).subgroupOf H → H)
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i) :
    Function.Bijective (doubleCosetQuotientProdOfRepFun H K a r) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, k₁⟩ ⟨j, k₂⟩ h
    have heq : (r i : G) * a * (k₁ : G) = (r j : G) * a * (k₂ : G) :=
      congrArg Subtype.val h
    have hcoset : ((r i : G) * a) • (K : Set G) = ((r j : G) * a) • (K : Set G) := by
      rw [leftCoset_eq_iff]
      have hmul : ((r i : G) * a)⁻¹ * ((r j : G) * a) = (k₁ : G) * (k₂ : G)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
        exact heq.symm
      rw [hmul]
      exact K.mul_mem k₁.property (K.inv_mem k₂.property)
    have hij : i = j := leftCoset_mul_injective_of_rep H K a hr hcoset
    subst hij
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
  · rintro ⟨x, hx⟩
    obtain ⟨h, hh, k, hk, rfl⟩ := mem_doubleCoset.mp hx
    let i : H ⧸ (MulAut.conj a • K).subgroupOf H := (⟨h, hh⟩ : H)
    have hcoset : (((r i : G) * a : G) : G ⧸ K) = ((h * a : G) : G ⧸ K) := by
      rw [leftCosetQuotientEmbedding_eq_of_rep H K a hr i]
      exact leftCosetQuotientEmbedding_mk H K a ⟨h, hh⟩
    have hmemK : ((r i : G) * a)⁻¹ * (h * a) ∈ K := QuotientGroup.eq.mp hcoset
    refine ⟨(i, ⟨((r i : G) * a)⁻¹ * (h * a) * k, K.mul_mem hmemK hk⟩), Subtype.ext ?_⟩
    change (r i : G) * a * (((r i : G) * a)⁻¹ * (h * a) * k) = h * a * k
    rw [← mul_assoc ((r i : G) * a), mul_inv_cancel_left]

/-- Equivalence between $(H / (H \cap a K a^{-1})) \times K$ and the double coset $H a K$
associated to a coset-representative section $r : H / (H \cap a K a^{-1}) \to H$, sending
$(i, k)$ to $(r(i) \cdot a) \cdot k$. -/
noncomputable def doubleCosetEquivQuotientProdOfRep (H K : Subgroup G) (a : G)
    (r : H ⧸ (MulAut.conj a • K).subgroupOf H → H)
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i) :
    (H ⧸ (MulAut.conj a • K).subgroupOf H) × K ≃ doubleCoset a (H : Set G) K :=
  Equiv.ofBijective (doubleCosetQuotientProdOfRepFun H K a r)
    (doubleCosetQuotientProdOfRepFun_bijective H K a r hr)

/-- Pointwise specification of `PaperLib.DoubleCoset.doubleCosetEquivQuotientProdOfRep` on
pairs $(i, k)$. -/
theorem doubleCosetEquivQuotientProdOfRep_def (H K : Subgroup G) (a : G)
    (r : H ⧸ (MulAut.conj a • K).subgroupOf H → H)
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) (k : K) :
    doubleCosetEquivQuotientProdOfRep H K a r hr (i, k) =
      ⟨(r i : G) * a * (k : G), mem_doubleCoset.mpr ⟨r i, (r i).property, k, k.property, rfl⟩⟩ :=
  (rfl)

/-- Underlying group element of `PaperLib.DoubleCoset.doubleCosetEquivQuotientProdOfRep` at
$(i, k)$. -/
@[simp, grind =]
theorem coe_doubleCosetEquivQuotientProdOfRep_apply (H K : Subgroup G) (a : G)
    (r : H ⧸ (MulAut.conj a • K).subgroupOf H → H)
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) (k : K) :
    (doubleCosetEquivQuotientProdOfRep H K a r hr (i, k) : G) = (r i : G) * a * (k : G) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.doubleCosetEquivQuotientProdOfRep` recovers $(i, k)$ on
$(r(i) \cdot a) \cdot k$. -/
@[simp]
theorem doubleCosetEquivQuotientProdOfRep_symm_mk (H K : Subgroup G) (a : G)
    (r : H ⧸ (MulAut.conj a • K).subgroupOf H → H)
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) (k : K)
    (hx : (r i : G) * a * (k : G) ∈ doubleCoset a (H : Set G) K) :
    (doubleCosetEquivQuotientProdOfRep H K a r hr).symm ⟨(r i : G) * a * (k : G), hx⟩ = (i, k) :=
  (doubleCosetEquivQuotientProdOfRep H K a r hr).symm_apply_apply (i, k)

/-- Multiplying out the components of
`(PaperLib.DoubleCoset.doubleCosetEquivQuotientProdOfRep H K a r hr).symm x` recovers $x$. -/
@[simp, grind =]
theorem mul_coe_doubleCosetEquivQuotientProdOfRep_symm_apply (H K : Subgroup G) (a : G)
    (r : H ⧸ (MulAut.conj a • K).subgroupOf H → H)
    (hr : ∀ i, (r i : H ⧸ (MulAut.conj a • K).subgroupOf H) = i)
    (x : doubleCoset a (H : Set G) K) :
    (r ((doubleCosetEquivQuotientProdOfRep H K a r hr).symm x).1 : G) * a *
      (((doubleCosetEquivQuotientProdOfRep H K a r hr).symm x).2 : G) = (x : G) :=
  congrArg Subtype.val ((doubleCosetEquivQuotientProdOfRep H K a r hr).apply_symm_apply x)

/-- Canonical equivalence between $(H / (H \cap a K a^{-1})) \times K$ and the double coset
$H a K$, sending $(i, k)$ to $(i.\mathrm{out} \cdot a) \cdot k$. -/
noncomputable def doubleCosetEquivQuotientProd (H K : Subgroup G) (a : G) :
    (H ⧸ (MulAut.conj a • K).subgroupOf H) × K ≃ doubleCoset a (H : Set G) K :=
  doubleCosetEquivQuotientProdOfRep H K a Quotient.out QuotientGroup.out_eq'

/-- Pointwise specification of `PaperLib.DoubleCoset.doubleCosetEquivQuotientProd` on pairs
$(i, k)$. -/
theorem doubleCosetEquivQuotientProd_def (H K : Subgroup G) (a : G)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) (k : K) :
    doubleCosetEquivQuotientProd H K a (i, k) =
      ⟨(i.out : G) * a * (k : G), mem_doubleCoset.mpr ⟨i.out, i.out.property, k, k.property,
        rfl⟩⟩ :=
  (rfl)

/-- Underlying group element of `PaperLib.DoubleCoset.doubleCosetEquivQuotientProd` at $(i, k)$. -/
@[simp, grind =]
theorem coe_doubleCosetEquivQuotientProd_apply (H K : Subgroup G) (a : G)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) (k : K) :
    (doubleCosetEquivQuotientProd H K a (i, k) : G) = (i.out : G) * a * (k : G) :=
  (rfl)

/-- The inverse of `PaperLib.DoubleCoset.doubleCosetEquivQuotientProd` recovers $(i, k)$ on
$(i.\mathrm{out} \cdot a) \cdot k$. -/
@[simp]
theorem doubleCosetEquivQuotientProd_symm_mk (H K : Subgroup G) (a : G)
    (i : H ⧸ (MulAut.conj a • K).subgroupOf H) (k : K)
    (hx : (i.out : G) * a * (k : G) ∈ doubleCoset a (H : Set G) K) :
    (doubleCosetEquivQuotientProd H K a).symm ⟨(i.out : G) * a * (k : G), hx⟩ = (i, k) :=
  (doubleCosetEquivQuotientProd H K a).symm_apply_apply (i, k)

/-- Multiplying out the components of
`(PaperLib.DoubleCoset.doubleCosetEquivQuotientProd H K a).symm x` recovers $x$. -/
@[simp, grind =]
theorem mul_coe_doubleCosetEquivQuotientProd_symm_apply (H K : Subgroup G) (a : G)
    (x : doubleCoset a (H : Set G) K) :
    (((doubleCosetEquivQuotientProd H K a).symm x).1.out : G) * a *
      (((doubleCosetEquivQuotientProd H K a).symm x).2 : G) = (x : G) :=
  congrArg Subtype.val ((doubleCosetEquivQuotientProd H K a).apply_symm_apply x)

/-- Unconditional cardinality formula for a double coset: $|H a K| = [H : H \cap a K a^{-1}] \cdot
|K|$, where infinite factors evaluate to `0` under `Nat.card` and `Subgroup.relIndex`. -/
theorem card_doubleCoset_eq_relIndex_mul_card (H K : Subgroup G) (a : G) :
    Nat.card (doubleCoset a (H : Set G) K) = (MulAut.conj a • K).relIndex H * Nat.card K := by
  rw [← Nat.card_congr (doubleCosetEquivQuotientProd H K a), Nat.card_prod]
  rfl

/-- A double coset $H a K$ in a group $G$ is finite if and only if both subgroups $H$ and $K$ are
finite. -/
@[simp, grind =]
theorem finite_doubleCoset_iff (H K : Subgroup G) (a : G) :
    (doubleCoset a (H : Set G) K).Finite ↔ Finite H ∧ Finite K := by
  rw [← Set.finite_coe_iff]
  refine ⟨fun hfin ↦ ⟨?_, ?_⟩, fun ⟨hH, hK⟩ ↦ ?_⟩
  · refine Finite.of_injective
      (fun h : H ↦ (⟨(h : G) * a * 1, mem_doubleCoset.mpr ⟨h, h.property, 1, K.one_mem, rfl⟩⟩ :
        doubleCoset a (H : Set G) K)) fun h₁ h₂ heq ↦ Subtype.ext ?_
    exact mul_right_cancel (mul_right_cancel (congrArg Subtype.val heq))
  · refine Finite.of_injective
      (fun k : K ↦ (⟨1 * a * (k : G), mem_doubleCoset.mpr ⟨1, H.one_mem, k, k.property, rfl⟩⟩ :
        doubleCoset a (H : Set G) K)) fun k₁ k₂ heq ↦ Subtype.ext ?_
    exact mul_left_cancel (congrArg Subtype.val heq)
  · exact Finite.of_equiv _ (doubleCosetEquivQuotientProd H K a)

/-- If $H$ and $K$ are finite subgroups of $G$ of equal cardinality, then for every $a \in G$ the
left relative index $[H : H \cap a K a^{-1}]$ equals $[K : K \cap a^{-1} H a]$. -/
theorem relIndex_conj_eq_relIndex_conj_inv_of_card_eq {H K : Subgroup G} [Finite H]
    (hcard : Nat.card H = Nat.card K) (a : G) :
    (MulAut.conj a • K).relIndex H = (MulAut.conj a⁻¹ • H).relIndex K := by
  have hinv : Nat.card (doubleCoset a (H : Set G) K) =
      Nat.card (doubleCoset a⁻¹ (K : Set G) H) := by
    rw [← doubleCoset_inv, ← Set.image_inv_eq_inv, Nat.card_image_of_injective inv_injective]
  rw [card_doubleCoset_eq_relIndex_mul_card, card_doubleCoset_eq_relIndex_mul_card, ← hcard]
    at hinv
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H)) hinv

/-- For a finite subgroup $H \le G$ and any $a \in G$, the relative indices
$[H : H \cap a H a^{-1}]$ and $[H : H \cap a^{-1} H a]$ are equal. -/
theorem relIndex_conj_self_eq_inv (H : Subgroup G) [Finite H] (a : G) :
    (MulAut.conj a • H).relIndex H = (MulAut.conj a⁻¹ • H).relIndex H :=
  relIndex_conj_eq_relIndex_conj_inv_of_card_eq rfl a

end QuotientProdEquiv

section Commensurable

variable {G : Type*} [Group G]

/-- The left-coset decomposition quotient $H / (H \cap g K g^{-1})$ of $H g K$ is finite if and
only if $g K g^{-1}$ has finite relative index in $H$. -/
theorem finite_leftDecomp_iff (H K : Subgroup G) (g : G) :
    Finite (H ⧸ (MulAut.conj g • K).subgroupOf H) ↔ (MulAut.conj g • K).IsFiniteRelIndex H := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient]

/-- The right-coset decomposition quotient $K / (K \cap g^{-1} H g)$ of $H g K$ is finite if and
only if $H$ has finite relative index in $g K g^{-1}$. -/
theorem finite_rightDecomp_iff (H K : Subgroup G) (g : G) :
    Finite (K ⧸ (MulAut.conj g⁻¹ • H).subgroupOf K) ↔
      H.IsFiniteRelIndex (MulAut.conj g • K) := by
  rw [← Subgroup.finiteIndex_iff_finite_quotient, ← Subgroup.isFiniteRelIndex_iff_finiteIndex,
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
    ← Subgroup.relIndex_pointwise_smul (MulAut.conj g) (MulAut.conj g⁻¹ • H) K]
  simp [← mul_smul]

/-- Subgroups $H$ and $g K g^{-1}$ are commensurable if and only if both decomposition quotients
$H / (H \cap g K g^{-1})$ and $K / (K \cap g^{-1} H g)$ are finite. -/
theorem commensurable_conj_iff_finite_decompositions (H K : Subgroup G) (g : G) :
    H.Commensurable (MulAut.conj g • K) ↔
      Finite (H ⧸ (MulAut.conj g • K).subgroupOf H) ∧
        Finite (K ⧸ (MulAut.conj g⁻¹ • H).subgroupOf K) := by
  rw [Subgroup.Commensurable, and_comm, ← finite_leftDecomp_iff, ← finite_rightDecomp_iff]

/-- An element $g \in G$ lies in the commensurator of $H$ if and only if both
$H / (H \cap g H g^{-1})$ and $H / (H \cap g^{-1} H g)$ are finite. -/
theorem mem_commensurator_iff_finite_decompositions (H : Subgroup G) (g : G) :
    g ∈ Subgroup.Commensurable.commensurator H ↔
      Finite (H ⧸ (MulAut.conj g • H).subgroupOf H) ∧
        Finite (H ⧸ (MulAut.conj g⁻¹ • H).subgroupOf H) := by
  rw [Subgroup.Commensurable.commensurator_mem_iff, Subgroup.Commensurable.comm,
    commensurable_conj_iff_finite_decompositions]

end Commensurable

section OrbitQuotientEquivs

variable {G : Type*} [Group G]

private def quotientToLeftCosetOrbit (H K : Subgroup G) (q : Quotient (K : Set G) H) :
    MulAction.orbitRel.Quotient K (G ⧸ H) :=
  Quotient.liftOn' q (fun g ↦ Quotient.mk'' (g : G ⧸ H)) fun a b hab ↦ by
    refine (Quotient.sound' ?_).symm
    rw [MulAction.orbitRel_apply, ← TauCeti.mem_doubleCoset_iff_mk_mem_orbit]
    exact mem_doubleCoset.mpr (rel_iff.mp hab)

private def leftCosetOrbitToQuotient (H K : Subgroup G)
    (q : MulAction.orbitRel.Quotient K (G ⧸ H)) : Quotient (K : Set G) H :=
  Quotient.liftOn' q
    (fun c : G ⧸ H ↦ Quotient.liftOn' c (mk K H) fun a b hab ↦ by
      rw [eq]
      exact ⟨1, K.one_mem, a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab,
        by rw [one_mul, mul_inv_cancel_left]⟩)
    fun c₁ c₂ hc ↦ by
      induction c₁ using QuotientGroup.induction_on with
      | H a =>
        induction c₂ using QuotientGroup.induction_on with
        | H b =>
          rw [MulAction.orbitRel_apply, ← TauCeti.mem_doubleCoset_iff_mk_mem_orbit] at hc
          exact (TauCeti.doubleCosetMk_eq_mk_iff_mem K H b a).mpr hc

/-- Canonical equivalence $K \backslash G / H \simeq K \backslash (G / H)$ identifying the
$K$-$H$ double coset of $g$ with the $K$-orbit of the left coset $g H \in G / H$. -/
noncomputable def quotientEquivLeftCosetOrbit (H K : Subgroup G) :
    Quotient (K : Set G) H ≃ MulAction.orbitRel.Quotient K (G ⧸ H) where
  toFun := quotientToLeftCosetOrbit H K
  invFun := leftCosetOrbitToQuotient H K
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun c ↦ QuotientGroup.induction_on c fun _ ↦ rfl

/-- `PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit` sends the double coset $K g H$ to the
$K$-orbit of $g H$. -/
@[simp, grind =]
theorem quotientEquivLeftCosetOrbit_mk (H K : Subgroup G) (g : G) :
    quotientEquivLeftCosetOrbit H K (mk K H g) = Quotient.mk'' (g : G ⧸ H) :=
  (rfl)

/-- Pointwise specification of `PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit` via the chosen
representative `q.out`. -/
theorem quotientEquivLeftCosetOrbit_def (H K : Subgroup G) (q : Quotient (K : Set G) H) :
    quotientEquivLeftCosetOrbit H K q = Quotient.mk'' (q.out : G ⧸ H) :=
  (congrArg (quotientEquivLeftCosetOrbit H K) (out_eq' q).symm).trans
    (quotientEquivLeftCosetOrbit_mk H K q.out)

/-- The inverse of `PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit` sends the $K$-orbit of $g H$
to $K g H$. -/
@[simp, grind =]
theorem quotientEquivLeftCosetOrbit_symm_mk (H K : Subgroup G) (g : G) :
    (quotientEquivLeftCosetOrbit H K).symm (Quotient.mk'' (g : G ⧸ H)) = mk K H g :=
  (rfl)

private def quotientStabilizerToOrbit {X : Type*} [MulAction G X] (K : Subgroup G) (x₀ : X)
    (q : Quotient (K : Set G) (MulAction.stabilizer G x₀)) : MulAction.orbitRel.Quotient K X :=
  Quotient.liftOn' q (fun g ↦ Quotient.mk'' (g • x₀)) fun a b hab ↦
    ((Quotient.sound' ((TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer K x₀ b a).mpr
      (mem_doubleCoset.mpr (rel_iff.mp hab)))).symm)

private lemma quotientStabilizerToOrbit_bijective {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] (K : Subgroup G) (x₀ : X) :
    Function.Bijective (quotientStabilizerToOrbit K x₀) := by
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h a =>
      induction q₂ using Quotient.inductionOn with
      | h b =>
        have horb : MulAction.orbitRel K X (a • x₀) (b • x₀) := Quotient.exact' h
        exact (TauCeti.doubleCosetMk_eq_mk_iff_mem K (MulAction.stabilizer G x₀) b a).mpr
          ((TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer K x₀ a b).mp horb)
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
      exact ⟨mk K (MulAction.stabilizer G x₀) g, rfl⟩

/-- For a pretransitive action of $G$ on $X$ with basepoint $x_0 \in X$, the double-coset quotient
$K \backslash G / G_{x_0}$ is in canonical bijection with the orbit space $K \backslash X$ via
$K g G_{x_0} \mapsto K \cdot (g \cdot x_0)$. -/
noncomputable def quotientStabilizerEquivOrbit {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] (K : Subgroup G) (x₀ : X) :
    Quotient (K : Set G) (MulAction.stabilizer G x₀) ≃ MulAction.orbitRel.Quotient K X :=
  Equiv.ofBijective (quotientStabilizerToOrbit K x₀)
    (quotientStabilizerToOrbit_bijective K x₀)

/-- `PaperLib.DoubleCoset.quotientStabilizerEquivOrbit` sends the double coset $K g G_{x_0}$ to the
$K$-orbit of $g \cdot x_0$. -/
@[simp, grind =]
theorem quotientStabilizerEquivOrbit_mk {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] (K : Subgroup G) (x₀ : X) (g : G) :
    quotientStabilizerEquivOrbit K x₀ (mk K (MulAction.stabilizer G x₀) g) =
      Quotient.mk'' (g • x₀) :=
  (rfl)

/-- Pointwise specification of `PaperLib.DoubleCoset.quotientStabilizerEquivOrbit` via the chosen
representative `q.out`. -/
theorem quotientStabilizerEquivOrbit_def {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] (K : Subgroup G) (x₀ : X)
    (q : Quotient (K : Set G) (MulAction.stabilizer G x₀)) :
    quotientStabilizerEquivOrbit K x₀ q = Quotient.mk'' (q.out • x₀) :=
  (congrArg (quotientStabilizerEquivOrbit K x₀) (out_eq' q).symm).trans
    (quotientStabilizerEquivOrbit_mk K x₀ q.out)

/-- The inverse of `PaperLib.DoubleCoset.quotientStabilizerEquivOrbit` sends the $K$-orbit of
$g \cdot x_0$ to $K g G_{x_0}$. -/
@[simp, grind =]
theorem quotientStabilizerEquivOrbit_symm_mk_smul {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] (K : Subgroup G) (x₀ : X) (g : G) :
    (quotientStabilizerEquivOrbit K x₀).symm (Quotient.mk'' (g • x₀)) =
      mk K (MulAction.stabilizer G x₀) g :=
  (quotientStabilizerEquivOrbit K x₀).symm_apply_eq.mpr
    (quotientStabilizerEquivOrbit_mk K x₀ g).symm

end OrbitQuotientEquivs

section TwoDoubleCosets

variable {G : Type*} [Group G]

/-- A subgroup $B \le G$ has a single $B$-$B$ double coset if and only if $B = \top$. -/
@[simp]
theorem card_quotient_self_eq_one_iff (B : Subgroup G) :
    Nat.card (Quotient (B : Set G) B) = 1 ↔ B = ⊤ := by
  rw [Nat.card_eq_one_iff_unique, and_iff_left ⟨mk B B 1⟩,
    TauCeti.subsingleton_doubleCosetQuotient_iff, coe_mul_coe, ← Subgroup.coe_top,
    SetLike.coe_set_eq]

/-- A subgroup $B \le G$ has exactly two $B$-$B$ double cosets if and only if there exists
$w \notin B$ such that every element $g \notin B$ belongs to $B w B$. -/
theorem card_quotient_self_eq_two_iff (B : Subgroup G) :
    Nat.card (Quotient (B : Set G) B) = 2 ↔
      ∃ w ∉ B, ∀ g ∉ B, g ∈ doubleCoset w (B : Set G) B := by
  rw [Nat.card_eq_two_iff' (mk B B 1)]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq1, huniq⟩
    induction q using Quotient.inductionOn with
    | h w =>
      have hw : w ∉ B := fun hwB ↦ hq1 ((TauCeti.doubleCosetMk_eq_mk_one_iff_mem B w).mpr hwB)
      refine ⟨w, hw, fun g hg ↦ ?_⟩
      have hg1 : mk B B g ≠ mk B B 1 :=
        fun h ↦ hg ((TauCeti.doubleCosetMk_eq_mk_one_iff_mem B g).mp h)
      exact (TauCeti.doubleCosetMk_eq_mk_iff_mem B B w g).mp (huniq (mk B B g) hg1)
  · rintro ⟨w, hw, hcell⟩
    refine ⟨mk B B w, fun h ↦ hw ((TauCeti.doubleCosetMk_eq_mk_one_iff_mem B w).mp h),
      fun q hq ↦ ?_⟩
    induction q using Quotient.inductionOn with
    | h g =>
      have hg : g ∉ B := fun hgB ↦ hq ((TauCeti.doubleCosetMk_eq_mk_one_iff_mem B g).mpr hgB)
      exact (TauCeti.doubleCosetMk_eq_mk_iff_mem B B w g).mpr (hcell g hg)

/-- Every subgroup $B \le G$ whose double-coset space $B \backslash G / B$ has cardinality $2$ is a
maximal proper subgroup (`IsCoatom B`). -/
theorem isCoatom_of_card_quotient_self_eq_two {B : Subgroup G}
    (h : Nat.card (Quotient (B : Set G) B) = 2) : IsCoatom B := by
  obtain ⟨w, hw, hcell⟩ := (card_quotient_self_eq_two_iff B).mp h
  refine ⟨fun htop ↦ hw (htop ▸ Subgroup.mem_top w), fun P hBP ↦ ?_⟩
  exact (Subgroup.eq_or_eq_top_of_le_of_notMem_imp_mem_doubleCoset B P w
    (fun {g} hg ↦ hcell g hg) hBP.le).resolve_left hBP.ne'

/-- Burnside–Wielandt criterion: for a pretransitive action of $G$ on a nontrivial type $X$ with
basepoint $x_0 \in X$, the stabilizer $G_{x_0}$ has exactly two double cosets in $G$ if and only if
$G$ acts $2$-pretransitively on $X$. -/
theorem card_quotient_stabilizer_eq_two_iff_isMultiplyPretransitive {X : Type*} [MulAction G X]
    [Nontrivial X] [MulAction.IsPretransitive G X] (x₀ : X) :
    Nat.card (Quotient (MulAction.stabilizer G x₀ : Set G) (MulAction.stabilizer G x₀)) = 2 ↔
      MulAction.IsMultiplyPretransitive G X 2 := by
  let B := MulAction.stabilizer G x₀
  rw [card_quotient_self_eq_two_iff, MulAction.is_two_pretransitive_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, _hwB, hcell⟩
    have hstep : ∀ {u v : X}, u ≠ v → ∃ g : G, g • x₀ = u ∧ g • (w • x₀) = v := by
      intro u v huv
      obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x₀ u
      obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G x₀ (h⁻¹ • v)
      have hkB : k ∉ B := by
        intro hk_mem
        rw [MulAction.mem_stabilizer_iff.mp hk_mem] at hk
        exact huv (by simpa using congrArg (h • ·) hk)
      have horb : MulAction.orbitRel B X (k • x₀) (w • x₀) :=
        (TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer B x₀ k w).mpr (hcell k hkB)
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at horb
      obtain ⟨b, hb⟩ := horb
      refine ⟨h * (b : G), ?_, ?_⟩
      · rw [mul_smul, MulAction.mem_stabilizer_iff.mp b.property]
      · rw [mul_smul, ← Subgroup.smul_def, hb, hk, smul_inv_smul]
    intro a b c d hab hcd
    obtain ⟨g₁, ha, hb⟩ := hstep hab
    obtain ⟨g₂, hc, hd⟩ := hstep hcd
    refine ⟨g₂ * g₁⁻¹, ?_, ?_⟩
    · rw [mul_smul, ← ha, inv_smul_smul, hc]
    · rw [mul_smul, ← hb, inv_smul_smul, hd]
  · intro h2
    obtain ⟨y, hy⟩ := exists_ne x₀
    obtain ⟨w, rfl⟩ := MulAction.exists_smul_eq G x₀ y
    have hwB : w ∉ B := fun hw ↦ hy (MulAction.mem_stabilizer_iff.mp hw)
    refine ⟨w, hwB, fun g hgB ↦ ?_⟩
    have hg : x₀ ≠ g • x₀ := Ne.symm (fun h ↦ hgB (MulAction.mem_stabilizer_iff.mpr h))
    obtain ⟨b, hbx₀, hbw⟩ := h2 hy.symm hg
    have hbB : b ∈ B := MulAction.mem_stabilizer_iff.mpr hbx₀
    have hrB : (b * w)⁻¹ * g ∈ B := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hbw, mul_inv_rev, mul_smul, inv_smul_smul,
        inv_smul_smul]
    exact mem_doubleCoset.mpr ⟨b, hbB, (b * w)⁻¹ * g, hrB, (mul_inv_cancel_left (b * w) g).symm⟩

end TwoDoubleCosets

section Witnesses

-- Counterexample showing the converse of
-- `PaperLib.DoubleCoset.isCoatom_of_card_quotient_self_eq_two` fails in general: in
-- `Multiplicative (ZMod 3)`, the trivial subgroup `⊥` is maximal (`IsCoatom`), yet
-- `|⊥ \ G / ⊥| = 3 ≠ 2`.
example :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      IsCoatom (⊥ : Subgroup (Multiplicative (ZMod 3))) ∧
      Nat.card (Quotient (⊥ : Subgroup (Multiplicative (ZMod 3)))
        ((⊥ : Subgroup (Multiplicative (ZMod 3))) : Set (Multiplicative (ZMod 3)))) = 3 ∧
      Nat.card (Quotient (⊥ : Subgroup (Multiplicative (ZMod 3)))
        ((⊥ : Subgroup (Multiplicative (ZMod 3))) : Set (Multiplicative (ZMod 3)))) ≠ 2 := by
  have hcardG : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcardQ : Nat.card (Quotient (⊥ : Subgroup (Multiplicative (ZMod 3)))
      ((⊥ : Subgroup (Multiplicative (ZMod 3))) : Set (Multiplicative (ZMod 3)))) = 3 := by
    rw [left_bot_eq_left_quot, ← Subgroup.index_eq_card, Subgroup.index_bot, hcardG]
  refine ⟨inferInstance, ⟨bot_ne_top, fun P hP ↦ ?_⟩, hcardQ, ?_⟩
  · have hdvd : Nat.card P ∣ 3 := by
      have h := Subgroup.card_subgroup_dvd_card P
      rwa [hcardG] at h
    have hne1 : Nat.card P ≠ 1 := mt Subgroup.card_eq_one.mp hP.ne'
    have hP3 : Nat.card P = 3 :=
      (Nat.prime_three.dvd_iff_eq hne1).mp hdvd |>.symm
    have hmul : 3 * P.index = 3 := by
      simpa [hP3, hcardG] using Subgroup.card_mul_index P
    exact Subgroup.index_eq_one.mp (by omega)
  · rw [hcardQ]
    decide

-- Active witness on `Equiv.Perm (Fin 3)` acting on `Fin 3`: the stabilizer of `0` has exactly two
-- double cosets, is a maximal proper subgroup, and `Equiv.Perm (Fin 3)` acts 2-pretransitively on
-- `Fin 3`.
example :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Nat.card (Quotient
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) : Set (Equiv.Perm (Fin 3)))
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))) = 2 ∧
      IsCoatom (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) ∧
      MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 3)) (Fin 3) 2 := by
  have hcard : Nat.card (Quotient
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) : Set (Equiv.Perm (Fin 3)))
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))) = 2 :=
    TauCeti.card_doubleCosetQuotient_stabilizer (0 : Fin 3)
  exact ⟨inferInstance, hcard, isCoatom_of_card_quotient_self_eq_two hcard,
    (card_quotient_stabilizer_eq_two_iff_isMultiplyPretransitive (0 : Fin 3)).mp hcard⟩

end Witnesses

end PaperLib.DoubleCoset
