module

import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RingTheory.TraceFunctional.Radical

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.RingTheory.Semisimple.NilpotentIdeal

/-!
# Signed Graded Realizations, Trace Radicals, and Jannsen's Algebraic Semisimplicity Lemma

This module formalizes the characteristic-free algebraic core of Uwe Jannsen's 1992 theorem on pure
motives modulo numerical equivalence. Given a field extension $F \hookrightarrow K$, an $F$-algebra
$A$, finite-dimensional $K$-vector spaces $(V_i)_{i \in I}$, $F$-algebra homomorphisms
$\sigma_i : A \to \mathrm{End}_K(V_i)$, weights $w_i \in K$, and $\tau : A \to F$ realized by
$\iota(\tau(a)) = \sum_{i \in I} w_i \, \mathrm{tr}_K(\sigma_i(a))$, we prove shifted Vandermonde
power-sum cancellation, eigenvalue power-sum trace identities, homological kernel containment, the
Betti-squared bound
$\mathrm{dim}_F(A / \mathrm{rad}(\tau)) \le \sum_{i \in I} (\mathrm{dim}_K V_i)^2$,
and semisimplicity of $A / \mathrm{rad}(\tau)$.

## Main definitions

- `PaperLib.LinearMap.IsWeightedTraceRealization`: weighted graded trace realization predicate.
- `PaperLib.LinearMap.mulOpposite`, `PaperLib.LinearMap.quotientTraceRadicalOpAlgEquiv`:
  opposite-algebra transport and quotient isomorphism.

## Main results

- `PaperLib.Finset.eq_zero_of_forall_sum_mul_pow_eq_zero_Ico`,
  `PaperLib.Fintype.eq_zero_of_forall_sum_mul_pow_eq_zero_Ico`: shifted Vandermonde power-sum
  cancellation.
- `PaperLib.Module.End.exists_trace_pow_eq_sum_pow`,
  `PaperLib.LinearMap.algebraMap_trace_pow_eq_trace_baseChange`: eigenvalue power-sum trace formula
  and scalar extension of traces of powers.
- `PaperLib.LinearMap.IsWeightedTraceRealization.mul_comm`,
  `PaperLib.LinearMap.IsWeightedTraceRealization.iInf_ker_le_traceRadical`,
  `PaperLib.LinearMap.IsWeightedTraceRealization.finiteDimensional_quotient`,
  `PaperLib.LinearMap.IsWeightedTraceRealization.finrank_quotient_le_sum_sq`: automatic traciality,
  homological kernel inclusion, finite-dimensionality, and Betti-squared dimension bound.
- `PaperLib.LinearMap.IsWeightedTraceRealization.apply_eq_zero_of_isNilpotent_mk`,
  `PaperLib.LinearMap.IsWeightedTraceRealization.eq_bot_of_forall_isNilpotent_left`,
  `PaperLib.LinearMap.IsWeightedTraceRealization.eq_bot_of_forall_isNilpotent_right`,
  `PaperLib.LinearMap.IsWeightedTraceRealization.jacobson_quotient_eq_bot`,
  `PaperLib.LinearMap.IsWeightedTraceRealization.isSemisimpleRing_quotient`: Jannsen's algebraic
  semisimplicity theorem.
- `PaperLib.LinearMap.IsWeightedTraceRealization.isSemisimpleRing_quotient_of_mulOpposite`:
  contravariant realization transport.
- `PaperLib.LinearMap.isSemisimpleRing_quotient_of_alternating_trace`,
  `PaperLib.LinearMap.finrank_quotient_le_sum_sq_of_alternating_trace`: alternating cohomological
  super-trace specialization.
- `PaperLib.AlgebraicGeometry.exists_isWeightedTraceRealization_rat`,
  `PaperLib.AlgebraicGeometry.exists_not_isWeightedTraceRealization_rat`: nontrivial positive and
  negative realization examples.

## References

- U. Jannsen, *Motives, numerical equivalence, and semi-simplicity*, Invent. Math. **107** (1992),
  447–452. DOI: `10.1007/bf01231898`.
- Y. André, *Une introduction aux motifs (motifs purs, motifs mixtes, périodes)*, Panoramas et
  Synthèses **17**, Société Mathématique de France, 2004.
- A. Huber and S. Müller-Stach, *Periods and Nori Motives*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **65**, Springer, 2017. DOI: `10.1007/978-3-319-50926-6`.
-/
public section

/-! ### Shifted Vandermonde Power-Sum Vanishing -/

namespace PaperLib.Finset

/-- Characteristic-free shifted Vandermonde power-sum vanishing over an integral domain: if `μ` is
injective on a finite set `s` with `μ a ≠ 0` for all `a ∈ s`, and the power sums
`∑ a ∈ s, c a * (μ a) ^ n` vanish for every integer `n` in `[r, r + s.card)`, then `c a = 0` for
every `a ∈ s`. -/
theorem eq_zero_of_forall_sum_mul_pow_eq_zero_Ico {α D : Type*} [CommRing D] [IsDomain D]
    {s : Finset α} {μ c : α → D} (hμ_inj : Set.InjOn μ s) (hμ_ne : ∀ a ∈ s, μ a ≠ 0) {r : ℕ}
    (hsum : ∀ n, r ≤ n → n < r + s.card → ∑ a ∈ s, c a * (μ a) ^ n = 0) :
    ∀ a ∈ s, c a = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert t s' ht ih =>
    have hcard : (insert t s').card = s'.card + 1 := Finset.card_insert_of_notMem ht
    have hμ_inj' : Set.InjOn μ s' := hμ_inj.mono (Finset.subset_insert t s')
    have hμ_ne' : ∀ a ∈ s', μ a ≠ 0 := fun a ha ↦ hμ_ne a (Finset.mem_insert_of_mem ha)
    let c' : α → D := fun a ↦ c a * (μ a - μ t)
    have hsum' : ∀ n, r ≤ n → n < r + s'.card → ∑ a ∈ s', c' a * (μ a) ^ n = 0 := by
      intro n hnr hnlt
      have hn0 : ∑ a ∈ insert t s', c a * (μ a) ^ n = 0 := hsum n hnr (by omega)
      have hn1 : ∑ a ∈ insert t s', c a * (μ a) ^ (n + 1) = 0 := hsum (n + 1) (by omega) (by omega)
      have hcomb :
          ∑ a ∈ insert t s', c a * (μ a) ^ (n + 1) -
            μ t * ∑ a ∈ insert t s', c a * (μ a) ^ n = 0 := by
        rw [hn1, hn0, mul_zero, sub_self]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ht] at hcomb
      have ht0 : c t * (μ t) ^ (n + 1) - μ t * (c t * (μ t) ^ n) = 0 := by ring
      rw [ht0, zero_add] at hcomb
      refine Eq.trans ?_ hcomb
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [c']
      ring
    have hc' := ih hμ_inj' hμ_ne' hsum'
    have hcs' : ∀ a ∈ s', c a = 0 := by
      intro a ha
      have ha_zero := hc' a ha
      have hsub_ne : μ a - μ t ≠ 0 := by
        intro hsub
        have heq : μ a = μ t := sub_eq_zero.mp hsub
        have hat : a = t :=
          hμ_inj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self t s') heq
        exact ht (hat ▸ ha)
      exact (mul_eq_zero.mp ha_zero).resolve_right hsub_ne
    have htr : ∑ a ∈ insert t s', c a * (μ a) ^ r = 0 := hsum r (le_refl r) (by omega)
    rw [Finset.sum_insert ht,
      Finset.sum_eq_zero (fun a ha ↦ by rw [hcs' a ha, zero_mul]), add_zero] at htr
    have hpow_ne : (μ t) ^ r ≠ 0 := pow_ne_zero r (hμ_ne t (Finset.mem_insert_self t s'))
    have hct : c t = 0 := (mul_eq_zero.mp htr).resolve_right hpow_ne
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hct
    · exact hcs' a ha'

end PaperLib.Finset

namespace PaperLib.Fintype

/-- Finite-type version of shifted Vandermonde power-sum cancellation: if `μ : α → D` is injective
with nonzero values in an integral domain `D` and `∑ a, c a * (μ a) ^ n = 0` for all
`r ≤ n < r + Fintype.card α`, then `c = 0`. -/
theorem eq_zero_of_forall_sum_mul_pow_eq_zero_Ico {α D : Type*} [Fintype α] [CommRing D]
    [IsDomain D] {μ c : α → D} (hμ_inj : Function.Injective μ) (hμ_ne : ∀ a, μ a ≠ 0) {r : ℕ}
    (hsum : ∀ n, r ≤ n → n < r + Fintype.card α → ∑ a, c a * (μ a) ^ n = 0) :
    c = 0 := by
  ext a
  exact PaperLib.Finset.eq_zero_of_forall_sum_mul_pow_eq_zero_Ico (s := Finset.univ)
    (fun _ _ _ _ h ↦ hμ_inj h) (fun x _ ↦ hμ_ne x)
    (fun n hnr hnlt ↦ hsum n hnr (by simpa using hnlt)) a (Finset.mem_univ a)

end PaperLib.Fintype

/-! ### Eigenvalue Power-Sum Formula and Base Change of Traces -/

namespace PaperLib.Module.End

/-- Over an algebraically closed field `L` of arbitrary characteristic, every linear endomorphism
`T` of a finite-dimensional `L`-vector space `V` admits a tuple of scalars
`lam : Fin (Module.finrank L V) → L` such that `LinearMap.trace L V (T ^ n) = ∑ j, (lam j) ^ n`
for every `n : ℕ`. -/
theorem exists_trace_pow_eq_sum_pow {L V : Type*} [Field L] [IsAlgClosed L] [AddCommGroup V]
    [Module L V] [FiniteDimensional L V] (T : Module.End L V) :
    ∃ lam : Fin (Module.finrank L V) → L,
      ∀ n : ℕ, LinearMap.trace L V (T ^ n) = ∑ j, (lam j) ^ n := by
  suffices ∀ d, Module.finrank L V = d →
      ∃ lam : Fin d → L, ∀ n : ℕ, LinearMap.trace L V (T ^ n) = ∑ j, (lam j) ^ n by
    exact this _ rfl
  intro d hd
  induction d generalizing V with
  | zero =>
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    refine ⟨Fin.elim0, fun n ↦ ?_⟩
    rw [Subsingleton.elim (T ^ n) 0, map_zero, Fintype.sum_empty]
  | succ d ih =>
    have hpos : 0 < Module.finrank L V := by omega
    have hV : Nontrivial V := Module.finrank_pos_iff.mp hpos
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    let W : Submodule L V := L ∙ v
    have hW_dim : Module.finrank L W = 1 := finrank_span_singleton hv.2
    have hQ_dim : Module.finrank L (V ⧸ W) = d := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      omega
    have hinv_one : ∀ x ∈ W, T x ∈ W := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c * μ, by rw [map_smul, hv.apply_eq_smul, smul_smul]⟩
    let TQ : Module.End L (V ⧸ W) := Submodule.mapQ W W T hinv_one
    obtain ⟨lamQ, hlamQ⟩ := ih TQ hQ_dim
    have hQ_pow : ∀ n : ℕ, W.mkQ ∘ₗ (T ^ n) = (TQ ^ n) ∘ₗ W.mkQ := by
      intro n
      induction n with
      | zero => ext x; simp
      | succ k ihk =>
        ext x
        rw [pow_succ', pow_succ', LinearMap.comp_apply, mul_apply_eq_comp, LinearMap.comp_apply,
          mul_apply_eq_comp]
        have hk := LinearMap.congr_fun ihk x
        simp only [LinearMap.comp_apply] at hk
        have h1 : W.mkQ (T ((T ^ k) x)) = TQ (W.mkQ ((T ^ k) x)) := by simp [TQ]
        rw [h1, hk]
    have hexact : Function.Exact W.subtype W.mkQ := by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
    refine ⟨Fin.cons μ lamQ, fun n ↦ ?_⟩
    have hinv_n : ∀ x ∈ W, (T ^ n) x ∈ W := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c * μ ^ n, by rw [map_smul, hv.pow_apply, smul_smul]⟩
    have hres : (T ^ n).restrict hinv_n = (μ ^ n) • LinearMap.id := by
      ext ⟨x, hx⟩
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      simp [hv.pow_apply, smul_smul, mul_comm]
    have htrW : LinearMap.trace L W ((T ^ n).restrict hinv_n) = μ ^ n := by
      rw [hres, map_smul, LinearMap.trace_id, hW_dim, Nat.cast_one, smul_eq_mul, mul_one]
    have htr := LinearMap.trace_eq_add_of_exact W.injective_subtype W.mkQ_surjective hexact
      (f := T ^ n) (fN := (T ^ n).restrict hinv_n) (fQ := TQ ^ n)
      (LinearMap.ext fun x ↦ rfl) (hQ_pow n)
    rw [htr, htrW, hlamQ n, Fin.sum_univ_succ, Fin.cons_zero]
    simp

end PaperLib.Module.End

namespace PaperLib.LinearMap

/-- Base-change invariance for traces of powers of a linear endomorphism along a commutative
algebra map `R →+* S` on a finite free `R`-module `W`. -/
theorem algebraMap_trace_pow_eq_trace_baseChange {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] [Module.Free R W] [Module.Finite R W] (S : Type*) [CommRing S] [Algebra R S]
    (f : Module.End R W) (n : ℕ) :
    algebraMap R S (LinearMap.trace R W (f ^ n)) =
      LinearMap.trace S (TensorProduct R S W) ((f.baseChange S) ^ n) := by
  rw [← LinearMap.baseChange_pow, LinearMap.trace_baseChange]

/-- If a finite weighted sum of traces of powers `∑ i, w i * tr((f i) ^ n)` over finite-dimensional
`K`-vector spaces vanishes for all `n ≥ r` (with `r ≥ 1`), then the first power sum
`∑ i, w i * tr(f i)` vanishes as well. -/
private theorem weighted_trace_eq_zero_of_eventually_pow_zero {K ι : Type*} [Field K] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (w : ι → K) (f : ∀ i, Module.End K (V i)) {r : ℕ}
    (hr : 1 ≤ r)
    (hvan : ∀ n, r ≤ n → ∑ i, w i * LinearMap.trace K (V i) ((f i) ^ n) = 0) :
    ∑ i, w i * LinearMap.trace K (V i) (f i) = 0 := by
  classical
  let L := AlgebraicClosure K
  have _ (i : ι) : FiniteDimensional L (TensorProduct K L (V i)) :=
    Module.Finite.base_change K L (V i)
  choose lam hlam using fun i ↦
    PaperLib.Module.End.exists_trace_pow_eq_sum_pow (LinearMap.baseChange L (f i))
  let S : Finset L := Finset.univ.biUnion fun i ↦
    (Finset.univ.image (lam i)).filter (· ≠ 0)
  let c : L → L := fun μ ↦
    ∑ i, algebraMap K L (w i) * (((Finset.univ.filter fun j ↦ lam i j = μ).card : ℕ) : L)
  have hpow_formula : ∀ n : ℕ, 1 ≤ n →
      algebraMap K L (∑ i, w i * LinearMap.trace K (V i) ((f i) ^ n)) =
        ∑ μ ∈ S, c μ * μ ^ n := by
    intro n hn
    rw [map_sum]
    simp_rw [map_mul, algebraMap_trace_pow_eq_trace_baseChange L, hlam]
    have hinner : ∀ i : ι,
        ∑ j : Fin (Module.finrank L (TensorProduct K L (V i))), (lam i j) ^ n =
          ∑ μ ∈ S, (((Finset.univ.filter fun j ↦ lam i j = μ).card : ℕ) : L) * μ ^ n := by
      intro i
      have hfib := Finset.sum_fiberwise_eq_sum_filter
        (Finset.univ : Finset (Fin (Module.finrank L (TensorProduct K L (V i))))) S
        (lam i) (fun j ↦ (lam i j) ^ n)
      have hfilt : ∑ j ∈ Finset.univ with lam i j ∈ S, (lam i j) ^ n =
          ∑ j : Fin (Module.finrank L (TensorProduct K L (V i))), (lam i j) ^ n := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hne : lam i j = 0 := by
          by_contra hnz
          exact hj ⟨Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hnz⟩⟩⟩
        rw [hne, zero_pow (by omega)]
      rw [← hfilt, ← hfib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]]
      simp
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp [c, Finset.sum_mul, mul_assoc]
  have hS_ne : ∀ μ ∈ S, μ ≠ 0 := by
    intro μ hμ
    obtain ⟨i, -, hmem⟩ := Finset.mem_biUnion.mp hμ
    exact (Finset.mem_filter.mp hmem).2
  have hc_zero : ∀ μ ∈ S, c μ = 0 :=
    PaperLib.Finset.eq_zero_of_forall_sum_mul_pow_eq_zero_Ico (s := S) (μ := fun x ↦ x) (c := c)
      (fun _ _ _ _ h ↦ h) hS_ne (r := r) fun n hnr _ ↦ by
        rw [← hpow_formula n (le_trans hr hnr), hvan n hnr, map_zero]
  have h1 := hpow_formula 1 (le_refl 1)
  simp only [pow_one] at h1
  have hsum_S : ∑ μ ∈ S, c μ * μ = 0 :=
    Finset.sum_eq_zero fun μ hμ ↦ by rw [hc_zero μ hμ, zero_mul]
  rw [hsum_S] at h1
  exact (algebraMap K L).injective (h1.trans (map_zero (algebraMap K L)).symm)

/-! ### Weighted Graded Linear Realizations and Dimension Bounds -/

section Realization

variable {F K A ι : Type*} [Field F] [Field K] [Algebra F K] [Ring A] [Algebra F A] [Fintype ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module F (V i)]
  [∀ i, IsScalarTower F K (V i)]

/-- An `F`-linear functional `τ : A →ₗ[F] F` on an `F`-algebra `A` is realized by the weighted
graded `K`-linear representation `(σ, w)` if `algebraMap F K (τ a)` equals the weighted trace
`∑ i, w i * LinearMap.trace K (V i) (σ i a)` for every `a : A`. -/
def IsWeightedTraceRealization (σ : ∀ i, A →ₐ[F] Module.End K (V i)) (w : ι → K)
    (τ : A →ₗ[F] F) : Prop :=
  ∀ a : A, algebraMap F K (τ a) = ∑ i, w i * LinearMap.trace K (V i) (σ i a)

/-- Definitional unfolding of `IsWeightedTraceRealization`. -/
theorem isWeightedTraceRealization_def (σ : ∀ i, A →ₐ[F] Module.End K (V i)) (w : ι → K)
    (τ : A →ₗ[F] F) :
    IsWeightedTraceRealization σ w τ =
      (∀ a : A, algebraMap F K (τ a) = ∑ i, w i * LinearMap.trace K (V i) (σ i a)) := by rfl

@[grind =]
theorem isWeightedTraceRealization_iff {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K}
    {τ : A →ₗ[F] F} :
    IsWeightedTraceRealization σ w τ ↔
      ∀ a : A, algebraMap F K (τ a) = ∑ i, w i * LinearMap.trace K (V i) (σ i a) := by rfl

namespace IsWeightedTraceRealization

/-- Evaluating `algebraMap F K (τ a)` along a weighted graded trace realization. -/
theorem algebraMap_apply {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) (a : A) :
    algebraMap F K (τ a) = ∑ i, w i * LinearMap.trace K (V i) (σ i a) :=
  hτ a

/-- Precomposing a weighted graded trace realization with an `F`-algebra homomorphism
`f : B →ₐ[F] A` yields a weighted graded trace realization on `B`. -/
theorem comp_algHom {B : Type*} [Ring B] [Algebra F B]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) (f : B →ₐ[F] A) :
    IsWeightedTraceRealization (fun i ↦ (σ i).comp f) w (τ ∘ₗ f.toLinearMap) :=
  fun b ↦ hτ (f b)

/-- Any `F`-linear functional realized by a weighted graded trace over an extension field `K` is
automatically tracial: `τ (a * b) = τ (b * a)` for all `a, b : A`. -/
theorem mul_comm {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) (a b : A) :
    τ (a * b) = τ (b * a) := by
  apply (algebraMap F K).injective
  rw [hτ (a * b), hτ (b * a)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul (σ i), map_mul (σ i), LinearMap.trace_mul_comm]

/-- The joint homological kernel `⨅ i, RingHom.ker (σ i)` is contained in the trace radical
`τ.traceRadical hτ.mul_comm`. -/
theorem iInf_ker_le_traceRadical {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K}
    {τ : A →ₗ[F] F} (hτ : IsWeightedTraceRealization σ w τ) :
    (⨅ i, RingHom.ker (σ i).toRingHom : Ideal A) ≤ τ.traceRadical hτ.mul_comm := by
  intro x hx
  rw [Ideal.mem_iInf] at hx
  rw [LinearMap.mem_traceRadical]
  intro y
  apply (algebraMap F K).injective
  rw [map_zero, hτ (x * y)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hxi : σ i x = 0 := RingHom.mem_ker.mp (hx i)
  rw [map_mul, hxi, zero_mul, map_zero, mul_zero]

private theorem exists_dual_representatives
    (τ : A →ₗ[F] F) (htr : ∀ x y, τ (x * y) = τ (y * x)) {m : ℕ}
    {u : Fin m → A ⧸ τ.traceRadical htr} (hu : LinearIndependent F u) :
    ∃ a b : Fin m → A,
      (∀ r, Ideal.Quotient.mk (τ.traceRadical htr) (a r) = u r) ∧
      ∀ r s, τ (a r * b s) = if r = s then 1 else 0 := by
  classical
  let Q := A ⧸ τ.traceRadical htr
  choose a ha using fun r ↦ Ideal.Quotient.mk_surjective (u r)
  let Φ : Q →ₗ[F] (Fin m → F) :=
    { toFun := fun v r ↦ τ.quotientTrace htr (u r * v)
      map_add' := fun v₁ v₂ ↦ by ext r; simp [mul_add]
      map_smul' := fun c v ↦ by ext r; simp [Algebra.mul_smul_comm] }
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hbot : (LinearMap.range Φ).dualAnnihilator ≠ ⊥ := by
      intro hbot
      apply hne
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := LinearMap.range Φ), hbot]
      simp
    obtain ⟨Λ, hΛ_mem, hΛ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let c : Fin m → F := fun r ↦ Λ (Pi.single r 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hΛ_ne
      refine (Pi.basisFun F (Fin m)).ext fun r ↦ ?_
      simpa [c, Pi.basisFun_apply] using congrFun hc0 r
    let w₀ : Q := ∑ r, c r • u r
    have hw₀_ne : w₀ ≠ 0 := fun hw₀ ↦
      hc_ne (funext (Fintype.linearIndependent_iff.mp hu c hw₀))
    have hw₀_rad : ∀ v : Q, τ.quotientTrace htr (w₀ * v) = 0 := by
      intro v
      rw [Submodule.mem_dualAnnihilator] at hΛ_mem
      have hΛΦ : Λ (Φ v) = 0 := hΛ_mem (Φ v) ⟨v, rfl⟩
      have hexp : Φ v = ∑ r, Φ v r • Pi.single r (1 : F) := by
        ext r
        simp [Pi.single_apply]
      rw [hexp, map_sum] at hΛΦ
      simp only [map_smul, smul_eq_mul] at hΛΦ
      have hsum : τ.quotientTrace htr (w₀ * v) = ∑ r, c r * Φ v r := by
        simp only [w₀, Finset.sum_mul, map_sum, Algebra.smul_mul_assoc, map_smul, smul_eq_mul, Φ]
        rfl
      rw [hsum]
      have hcomm : ∑ r, c r * Φ v r = ∑ r, Φ v r * Λ (Pi.single r 1) :=
        Finset.sum_congr rfl fun r _ ↦ _root_.mul_comm _ _
      exact hcomm.trans hΛΦ
    exact hw₀_ne (τ.quotientTrace_nondegenerate htr w₀ hw₀_rad)
  choose v hv using fun s ↦ hsurj (Pi.single s (1 : F))
  choose b hb using fun s ↦ Ideal.Quotient.mk_surjective (v s)
  refine ⟨a, b, ha, fun r s ↦ ?_⟩
  have key : Φ (v s) r = (Pi.single s (1 : F) : Fin m → F) r := congrFun (hv s) r
  change τ.quotientTrace htr (u r * v s) = _ at key
  rw [← ha r, ← hb s, ← map_mul, LinearMap.quotientTrace_mk] at key
  simpa [Pi.single_apply, eq_comm] using key

private theorem card_le_sum_sq_of_linearIndependent [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) {m : ℕ}
    {u : Fin m → A ⧸ τ.traceRadical hτ.mul_comm} (hu : LinearIndependent F u) :
    m ≤ ∑ i, (Module.finrank K (V i)) ^ 2 := by
  classical
  obtain ⟨a, b, -, hab⟩ := exists_dual_representatives τ hτ.mul_comm hu
  let E := ∀ i, Module.End K (V i)
  let σProd : Fin m → E := fun r i ↦ σ i (a r)
  have hli_K : LinearIndependent K σProd := by
    rw [Fintype.linearIndependent_iff]
    intro k hk s
    have hmul : ∀ i : ι, ∑ r : Fin m, k r • σ i (a r * b s) = 0 := by
      intro i
      have hi : ∑ r : Fin m, k r • σ i (a r) = 0 := by
        have hk_i := congrFun hk i
        rw [Finset.sum_apply, Pi.zero_apply] at hk_i
        exact hk_i
      have hmul_i := congrArg (fun f : Module.End K (V i) ↦ f * σ i (b s)) hi
      simp only [Finset.sum_mul, Algebra.smul_mul_assoc, zero_mul] at hmul_i
      simpa only [map_mul] using hmul_i
    have htr : ∑ i : ι, w i * LinearMap.trace K (V i) (∑ r : Fin m, k r • σ i (a r * b s)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hmul i, map_zero, mul_zero]
    simp_rw [map_sum, map_smul, smul_eq_mul, Finset.mul_sum] at htr
    rw [Finset.sum_comm] at htr
    have htr' : ∑ r : Fin m, k r * algebraMap F K (τ (a r * b s)) = 0 := by
      refine Eq.trans ?_ htr
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hτ (a r * b s), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hdelta : ∑ r : Fin m, k r * algebraMap F K (τ (a r * b s)) = k s := by
      simp_rw [hab]
      have hite : ∀ r : Fin m,
          k r * algebraMap F K (if r = s then (1 : F) else 0) = if r = s then k r else 0 := by
        intro r
        split_ifs <;> simp
      simp_rw [hite]
      simp
    exact hdelta.symm.trans htr'
  have hcard : m ≤ Module.finrank K E := by
    simpa using hli_K.fintype_card_le_finrank
  have hdimE : Module.finrank K E = ∑ i, (Module.finrank K (V i)) ^ 2 := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.finrank_linearMap, sq]
  exact hcard.trans_eq hdimE

private theorem rank_quotient_le_sum_sq [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) :
    Module.rank F (A ⧸ τ.traceRadical hτ.mul_comm) ≤
      ((∑ i, (Module.finrank K (V i)) ^ 2 : ℕ) : Cardinal) := by
  set D : ℕ := ∑ i, (Module.finrank K (V i)) ^ 2
  by_contra! hlt
  have hle : ((D + 1 : ℕ) : Cardinal) ≤ Module.rank F (A ⧸ τ.traceRadical hτ.mul_comm) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Cardinal.add_one_le_of_lt hlt
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_rank hle
  exact Nat.not_succ_le_self D (hτ.card_le_sum_sq_of_linearIndependent hu)

/-- Under a weighted graded trace realization on finite-dimensional `K`-vector spaces, the trace
radical quotient `A ⧸ τ.traceRadical hτ.mul_comm` is finite-dimensional over `F`. -/
theorem finiteDimensional_quotient [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) :
    FiniteDimensional F (A ⧸ τ.traceRadical hτ.mul_comm) := by
  have hlt : Module.rank F (A ⧸ τ.traceRadical hτ.mul_comm) < Cardinal.aleph0 :=
    lt_of_le_of_lt hτ.rank_quotient_le_sum_sq Cardinal.natCast_lt_aleph0
  exact Module.finite_of_rank_eq_nat (n := Module.finrank F (A ⧸ τ.traceRadical hτ.mul_comm))
    (Cardinal.cast_toNat_of_lt_aleph0 hlt).symm

/-- Uniform Betti-squared dimension bound: the `F`-dimension of `A ⧸ τ.traceRadical hτ.mul_comm` is
at most `∑ i, (Module.finrank K (V i)) ^ 2`. -/
theorem finrank_quotient_le_sum_sq [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) :
    Module.finrank F (A ⧸ τ.traceRadical hτ.mul_comm) ≤ ∑ i, (Module.finrank K (V i)) ^ 2 :=
  Module.finrank_le_of_rank_le hτ.rank_quotient_le_sum_sq

/-! ### Jannsen's Algebraic Semisimplicity Theorem -/

/-- Part (1) of Jannsen's algebraic lemma: if the residue class of `x : A` in
`A ⧸ τ.traceRadical hτ.mul_comm` is nilpotent, then `τ x = 0`. -/
theorem apply_eq_zero_of_isNilpotent_mk [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) {x : A}
    (hx : IsNilpotent (Ideal.Quotient.mk (τ.traceRadical hτ.mul_comm) x)) :
    τ x = 0 := by
  obtain ⟨r, hr⟩ := hx
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, LinearMap.mem_traceRadical] at hr
  let r' : ℕ := max r 1
  have hr'_pos : 1 ≤ r' := le_max_right r 1
  have hvan_F : ∀ n, r' ≤ n → τ (x ^ n) = 0 := by
    intro n hn
    have hle : r ≤ n := le_trans (le_max_left r 1) hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add]
    exact hr (x ^ m)
  have hvan_K : ∀ n, r' ≤ n → ∑ i, w i * LinearMap.trace K (V i) ((σ i x) ^ n) = 0 := by
    intro n hn
    have hmap : algebraMap F K (τ (x ^ n)) =
        ∑ i, w i * LinearMap.trace K (V i) ((σ i x) ^ n) := by
      simpa only [map_pow] using hτ (x ^ n)
    rw [← hmap, hvan_F n hn, map_zero]
  have hzero_K := weighted_trace_eq_zero_of_eventually_pow_zero w (fun i ↦ σ i x) hr'_pos hvan_K
  apply (algebraMap F K).injective
  rw [map_zero, hτ x]
  exact hzero_K

/-- On the quotient `A ⧸ τ.traceRadical hτ.mul_comm`, the descended trace functional vanishes on
every nilpotent element. -/
theorem quotientTrace_eq_zero_of_isNilpotent [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) {u : A ⧸ τ.traceRadical hτ.mul_comm}
    (hu : IsNilpotent u) :
    τ.quotientTrace hτ.mul_comm u = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [LinearMap.quotientTrace_mk]
  exact hτ.apply_eq_zero_of_isNilpotent_mk hu

/-- Part (2) of Jannsen's algebraic lemma (left ideals): every nil left ideal of
`A ⧸ τ.traceRadical hτ.mul_comm` is zero. -/
theorem eq_bot_of_forall_isNilpotent_left [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ)
    {L : Submodule (A ⧸ τ.traceRadical hτ.mul_comm) (A ⧸ τ.traceRadical hτ.mul_comm)}
    (hL : ∀ u ∈ L, IsNilpotent u) :
    L = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  refine τ.quotientTrace_nondegenerate hτ.mul_comm u fun y ↦ ?_
  rw [τ.quotientTrace_mul_comm hτ.mul_comm]
  exact hτ.quotientTrace_eq_zero_of_isNilpotent (hL (y * u) (L.smul_mem y hu))

/-- Part (2) of Jannsen's algebraic lemma (right ideals): every nil right ideal of
`A ⧸ τ.traceRadical hτ.mul_comm` is zero. -/
theorem eq_bot_of_forall_isNilpotent_right [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ)
    {R : Submodule (A ⧸ τ.traceRadical hτ.mul_comm)ᵐᵒᵖ (A ⧸ τ.traceRadical hτ.mul_comm)}
    (hR : ∀ u ∈ R, IsNilpotent u) :
    R = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  refine τ.quotientTrace_nondegenerate hτ.mul_comm u fun y ↦ ?_
  have hyu : u * y ∈ R := R.smul_mem (MulOpposite.op y) hu
  exact hτ.quotientTrace_eq_zero_of_isNilpotent (hR (u * y) hyu)

/-- Under a weighted graded trace realization on finite-dimensional `K`-vector spaces, the quotient
`A ⧸ τ.traceRadical hτ.mul_comm` is a left Artinian ring. -/
theorem isArtinianRing_quotient [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) :
    IsArtinianRing (A ⧸ τ.traceRadical hτ.mul_comm) := by
  have _ : FiniteDimensional F (A ⧸ τ.traceRadical hτ.mul_comm) := hτ.finiteDimensional_quotient
  exact IsArtinianRing.of_finite F (A ⧸ τ.traceRadical hτ.mul_comm)

/-- Part (3a) of Jannsen's algebraic lemma: the Jacobson radical of
`A ⧸ τ.traceRadical hτ.mul_comm` vanishes. -/
theorem jacobson_quotient_eq_bot [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) :
    Ring.jacobson (A ⧸ τ.traceRadical hτ.mul_comm) = ⊥ := by
  have _ : IsArtinianRing (A ⧸ τ.traceRadical hτ.mul_comm) := hτ.isArtinianRing_quotient
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson (A ⧸ τ.traceRadical hτ.mul_comm)
  refine hτ.eq_bot_of_forall_isNilpotent_left fun u hu ↦ ⟨k, ?_⟩
  have hmem : u ^ k ∈ Ring.jacobson (A ⧸ τ.traceRadical hτ.mul_comm) ^ k :=
    Ideal.pow_mem_pow hu k
  rwa [hk, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem

/-- Part (3b) of Jannsen's algebraic semisimplicity theorem: `A ⧸ τ.traceRadical hτ.mul_comm` is a
semisimple ring. -/
theorem isSemisimpleRing_quotient [∀ i, FiniteDimensional K (V i)]
    {σ : ∀ i, A →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w τ) :
    IsSemisimpleRing (A ⧸ τ.traceRadical hτ.mul_comm) := by
  have _ : IsArtinianRing (A ⧸ τ.traceRadical hτ.mul_comm) := hτ.isArtinianRing_quotient
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hτ.jacobson_quotient_eq_bot

end IsWeightedTraceRealization

end Realization

/-! ### Opposite-Algebra Transport and Contravariant Realizations -/

section OppositeRealization

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Pulling an `R`-linear functional `τ : A →ₗ[R] R` along `unop : Aᵐᵒᵖ →ₗ[R] A` produces the
corresponding `R`-linear functional on the opposite algebra `Aᵐᵒᵖ`. -/
def mulOpposite (τ : A →ₗ[R] R) : Aᵐᵒᵖ →ₗ[R] R :=
  τ ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap

theorem mulOpposite_def (τ : A →ₗ[R] R) :
    mulOpposite τ = τ ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap := by rfl

@[simp, grind =]
theorem mulOpposite_apply (τ : A →ₗ[R] R) (x : Aᵐᵒᵖ) :
    mulOpposite τ x = τ x.unop := by rfl

/-- Traciality of `τ : A →ₗ[R] R` transfers to `mulOpposite τ : Aᵐᵒᵖ →ₗ[R] R`. -/
theorem mulOpposite_mul_comm {τ : A →ₗ[R] R} (hτ : ∀ a b : A, τ (a * b) = τ (b * a))
    (x y : Aᵐᵒᵖ) : mulOpposite τ (x * y) = mulOpposite τ (y * x) := by
  simp only [mulOpposite_apply, MulOpposite.unop_mul]
  exact hτ y.unop x.unop

/-- An element `MulOpposite.op a` belongs to the trace radical of `mulOpposite τ` if and only if
`a` belongs to the trace radical of `τ`. -/
theorem op_mem_traceRadical_mulOpposite_iff {τ : A →ₗ[R] R}
    (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) {a : A} :
    MulOpposite.op a ∈ (mulOpposite τ).traceRadical (mulOpposite_mul_comm hτ) ↔
      a ∈ τ.traceRadical hτ := by
  simp only [LinearMap.mem_traceRadical, mulOpposite_apply, MulOpposite.unop_mul,
    MulOpposite.unop_op]
  refine ⟨fun ha y ↦ ?_, fun ha y ↦ ?_⟩
  · rw [hτ]
    exact ha (MulOpposite.op y)
  · rw [hτ]
    exact ha y.unop

/-- Canonical `R`-algebra isomorphism between `(A ⧸ τ.traceRadical hτ)ᵐᵒᵖ` and
`Aᵐᵒᵖ ⧸ (mulOpposite τ).traceRadical (mulOpposite_mul_comm hτ)`. -/
def quotientTraceRadicalOpAlgEquiv (τ : A →ₗ[R] R) (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) :
    (A ⧸ τ.traceRadical hτ)ᵐᵒᵖ ≃ₐ[R]
      Aᵐᵒᵖ ⧸ (mulOpposite τ).traceRadical (mulOpposite_mul_comm hτ) := by
  let I := τ.traceRadical hτ
  let J := (mulOpposite τ).traceRadical (mulOpposite_mul_comm hτ)
  let fwd : A ⧸ I →ₐ[R] (Aᵐᵒᵖ ⧸ J)ᵐᵒᵖ :=
    Ideal.Quotient.liftₐ I (AlgHom.opComm.symm (Ideal.Quotient.mkₐ R J)) fun a ha ↦
      MulOpposite.unop_injective <| by
        simpa [Ideal.Quotient.eq_zero_iff_mem, J] using
          (op_mem_traceRadical_mulOpposite_iff hτ).mpr ha
  let bwd : Aᵐᵒᵖ ⧸ J →ₐ[R] (A ⧸ I)ᵐᵒᵖ :=
    Ideal.Quotient.liftₐ J (AlgHom.op (Ideal.Quotient.mkₐ R I)) fun x hx ↦
      MulOpposite.unop_injective <| by
        simpa [Ideal.Quotient.eq_zero_iff_mem, I] using
          (op_mem_traceRadical_mulOpposite_iff hτ).mp (by simpa [J] using hx)
  exact AlgEquiv.ofAlgHom (AlgHom.opComm fwd) bwd
    (AlgHom.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl)
    (AlgHom.ext fun ⟨q⟩ ↦ MulOpposite.unop_injective <| by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rfl)

@[simp]
theorem quotientTraceRadicalOpAlgEquiv_mk (τ : A →ₗ[R] R)
    (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (a : A) :
    quotientTraceRadicalOpAlgEquiv τ hτ (MulOpposite.op (Ideal.Quotient.mk (τ.traceRadical hτ) a)) =
      Ideal.Quotient.mk ((mulOpposite τ).traceRadical (mulOpposite_mul_comm hτ))
        (MulOpposite.op a) := by rfl

@[simp]
theorem quotientTraceRadicalOpAlgEquiv_symm_mk (τ : A →ₗ[R] R)
    (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (x : Aᵐᵒᵖ) :
    (quotientTraceRadicalOpAlgEquiv τ hτ).symm
        (Ideal.Quotient.mk ((mulOpposite τ).traceRadical (mulOpposite_mul_comm hτ)) x) =
      MulOpposite.op (Ideal.Quotient.mk (τ.traceRadical hτ) x.unop) := by rfl

end OppositeRealization

section ContravariantRealization

variable {F K A ι : Type*} [Field F] [Field K] [Algebra F K] [Ring A] [Algebra F A] [Fintype ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module F (V i)]
  [∀ i, IsScalarTower F K (V i)] [∀ i, FiniteDimensional K (V i)]

/-- Contravariant Jannsen semisimplicity: if `σ : ∀ i, Aᵐᵒᵖ →ₐ[F] Module.End K (V i)` is a family
of contravariant `F`-algebra realizations (such as cohomology functors on categorical endomorphism
algebras) realizing `mulOpposite τ` with weights `w`, then `τ` is tracial on `A`, and
`A ⧸ τ.traceRadical _` is finite-dimensional over `F` of dimension at most
`∑ i, (Module.finrank K (V i)) ^ 2` and semisimple. -/
theorem IsWeightedTraceRealization.isSemisimpleRing_quotient_of_mulOpposite
    {σ : ∀ i, Aᵐᵒᵖ →ₐ[F] Module.End K (V i)} {w : ι → K} {τ : A →ₗ[F] F}
    (hτ : IsWeightedTraceRealization σ w (mulOpposite τ)) :
    ∃ hcomm : ∀ a b : A, τ (a * b) = τ (b * a),
      FiniteDimensional F (A ⧸ τ.traceRadical hcomm) ∧
      Module.finrank F (A ⧸ τ.traceRadical hcomm) ≤ ∑ i, (Module.finrank K (V i)) ^ 2 ∧
      IsSemisimpleRing (A ⧸ τ.traceRadical hcomm) := by
  have hcomm : ∀ a b : A, τ (a * b) = τ (b * a) := fun a b ↦ by
    simpa [mulOpposite_apply, ← MulOpposite.op_mul] using
      hτ.mul_comm (MulOpposite.op b) (MulOpposite.op a)
  have hfd_op : FiniteDimensional F (Aᵐᵒᵖ ⧸ (mulOpposite τ).traceRadical hτ.mul_comm) :=
    hτ.finiteDimensional_quotient
  let e : (A ⧸ τ.traceRadical hcomm) ≃ₗ[F]
      (Aᵐᵒᵖ ⧸ (mulOpposite τ).traceRadical hτ.mul_comm) :=
    (MulOpposite.opLinearEquiv F).trans (quotientTraceRadicalOpAlgEquiv τ hcomm).toLinearEquiv
  have hfd : FiniteDimensional F (A ⧸ τ.traceRadical hcomm) :=
    Module.Finite.equiv e.symm
  have hfinrank :
      Module.finrank F (A ⧸ τ.traceRadical hcomm) ≤ ∑ i, (Module.finrank K (V i)) ^ 2 := by
    rw [e.finrank_eq]
    exact hτ.finrank_quotient_le_sum_sq
  have hss_op : IsSemisimpleRing (Aᵐᵒᵖ ⧸ (mulOpposite τ).traceRadical hτ.mul_comm) :=
    hτ.isSemisimpleRing_quotient
  have hss_mop : IsSemisimpleRing (A ⧸ τ.traceRadical hcomm)ᵐᵒᵖ :=
    (quotientTraceRadicalOpAlgEquiv τ hcomm).symm.toRingEquiv.isSemisimpleRing
  exact ⟨hcomm, hfd, hfinrank, isSemisimpleRing_mulOpposite_iff.mp hss_mop⟩

end ContravariantRealization

/-! ### Specialization to Alternating Cohomological Super-Traces -/

section AlternatingSuperTrace

variable {F K A : Type*} [Field F] [Field K] [Algebra F K] [Ring A] [Algebra F A] {m : ℕ}
variable {V : Fin (m + 1) → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, Module F (V i)] [∀ i, IsScalarTower F K (V i)]

/-- Characterization of `IsWeightedTraceRealization` for the alternating Koszul weights
`fun i : Fin (m + 1) ↦ (-1 : K) ^ (i : ℕ)`. -/
theorem isWeightedTraceRealization_alternating_iff
    (σ : ∀ i : Fin (m + 1), A →ₐ[F] Module.End K (V i)) (τ : A →ₗ[F] F) :
    IsWeightedTraceRealization σ (fun i : Fin (m + 1) ↦ (-1 : K) ^ (i : ℕ)) τ ↔
      ∀ a : A, algebraMap F K (τ a) =
        ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) * LinearMap.trace K (V i) (σ i a) := by rfl

/-- Traciality `τ (a * b) = τ (b * a)` for an `F`-linear functional realized by an alternating
cohomological super-trace `∑ i : Fin (m + 1), (-1) ^ i * tr_K (σ i a)`. -/
theorem mul_comm_of_alternating_trace
    {σ : ∀ i : Fin (m + 1), A →ₐ[F] Module.End K (V i)} {τ : A →ₗ[F] F}
    (hτ : ∀ a : A, algebraMap F K (τ a) =
      ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) * LinearMap.trace K (V i) (σ i a))
    (a b : A) :
    τ (a * b) = τ (b * a) :=
  ((isWeightedTraceRealization_alternating_iff σ τ).mpr hτ).mul_comm a b

/-- Finite-dimensionality of `A ⧸ τ.traceRadical _` for an `F`-linear functional realized by an
alternating cohomological super-trace `∑ i : Fin (m + 1), (-1) ^ i * tr_K (σ i a)`. -/
theorem finiteDimensional_quotient_of_alternating_trace [∀ i, FiniteDimensional K (V i)]
    (σ : ∀ i : Fin (m + 1), A →ₐ[F] Module.End K (V i)) (τ : A →ₗ[F] F)
    (hτ : ∀ a : A, algebraMap F K (τ a) =
      ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) * LinearMap.trace K (V i) (σ i a)) :
    FiniteDimensional F (A ⧸ τ.traceRadical (mul_comm_of_alternating_trace hτ)) :=
  ((isWeightedTraceRealization_alternating_iff σ τ).mpr hτ).finiteDimensional_quotient

/-- Uniform Betti-squared dimension bound `dim_F (A ⧸ τ.traceRadical _) ≤ ∑ i, (dim_K (V i)) ^ 2`
for an alternating cohomological super-trace realization. -/
theorem finrank_quotient_le_sum_sq_of_alternating_trace [∀ i, FiniteDimensional K (V i)]
    (σ : ∀ i : Fin (m + 1), A →ₐ[F] Module.End K (V i)) (τ : A →ₗ[F] F)
    (hτ : ∀ a : A, algebraMap F K (τ a) =
      ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) * LinearMap.trace K (V i) (σ i a)) :
    Module.finrank F (A ⧸ τ.traceRadical (mul_comm_of_alternating_trace hτ)) ≤
      ∑ i : Fin (m + 1), (Module.finrank K (V i)) ^ 2 :=
  ((isWeightedTraceRealization_alternating_iff σ τ).mpr hτ).finrank_quotient_le_sum_sq

/-- Semisimplicity of `A ⧸ τ.traceRadical _` for an alternating cohomological super-trace
`∑ i : Fin (m + 1), (-1) ^ i * tr_K (σ i a)`. -/
theorem isSemisimpleRing_quotient_of_alternating_trace [∀ i, FiniteDimensional K (V i)]
    (σ : ∀ i : Fin (m + 1), A →ₐ[F] Module.End K (V i)) (τ : A →ₗ[F] F)
    (hτ : ∀ a : A, algebraMap F K (τ a) =
      ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) * LinearMap.trace K (V i) (σ i a)) :
    IsSemisimpleRing (A ⧸ τ.traceRadical (mul_comm_of_alternating_trace hτ)) :=
  ((isWeightedTraceRealization_alternating_iff σ τ).mpr hτ).isSemisimpleRing_quotient

end AlternatingSuperTrace

end PaperLib.LinearMap

/-! ### Nontriviality and Separation Witnesses -/

namespace PaperLib.AlgebraicGeometry

open DualNumber
open PaperLib.LinearMap (IsWeightedTraceRealization)

private theorem nontrivial_quotient_traceRadical {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {τ : A →ₗ[R] R} (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (h1 : τ 1 ≠ 0) :
    Nontrivial (A ⧸ τ.traceRadical hτ) :=
  Ideal.Quotient.nontrivial_iff.mpr (τ.traceRadical_ne_top hτ h1)

/-- Nontrivial positive witness over `ℚ`: the matrix trace on `Module.End ℚ (Fin 2 → ℚ)` satisfies
`PaperLib.LinearMap.IsWeightedTraceRealization` with unit weight on a single `2`-dimensional
degree. -/
theorem exists_isWeightedTraceRealization_rat :
    ∃ (σ : Fin 1 → Module.End ℚ (Fin 2 → ℚ) →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ))
      (w : Fin 1 → ℚ) (τ : Module.End ℚ (Fin 2 → ℚ) →ₗ[ℚ] ℚ),
      τ ≠ 0 ∧ IsWeightedTraceRealization σ w τ := by
  refine ⟨fun _ ↦ AlgHom.id ℚ _, fun _ ↦ 1, LinearMap.trace ℚ (Fin 2 → ℚ), ?_, ?_⟩
  · intro h0
    have h1 : LinearMap.trace ℚ (Fin 2 → ℚ) 1 = 0 := by rw [h0]; rfl
    rw [LinearMap.trace_one, Module.finrank_fin_fun] at h1
    norm_num at h1
  · intro a
    simp

/-- Nontrivial negative witness over `ℚ`: on `ℚ × ℚ` with the standard `1`-dimensional first
projection into `Module.End ℚ ℚ` and weight `1`, the second projection `τ (a, b) = b` is not
realized by `(σ, w)`. -/
theorem exists_not_isWeightedTraceRealization_rat :
    ∃ (σ : Fin 1 → (ℚ × ℚ) →ₐ[ℚ] Module.End ℚ ℚ)
      (w : Fin 1 → ℚ) (τ : (ℚ × ℚ) →ₗ[ℚ] ℚ),
      τ ≠ 0 ∧ ¬ IsWeightedTraceRealization σ w τ := by
  let σ₀ : (ℚ × ℚ) →ₐ[ℚ] Module.End ℚ ℚ :=
    (Algebra.lsmul ℚ ℚ ℚ).comp (AlgHom.fst ℚ ℚ ℚ)
  refine ⟨fun _ ↦ σ₀, fun _ ↦ 1, LinearMap.snd ℚ ℚ ℚ, ?_, ?_⟩
  · intro h0
    have h1 : (LinearMap.snd ℚ ℚ ℚ) (0, 1) = 0 := by rw [h0]; rfl
    norm_num at h1
  · intro hreal
    have h01 := hreal (0, 1)
    have htr0 : LinearMap.trace ℚ ℚ (σ₀ (0, 1)) = 0 := by
      have hz : σ₀ (0, 1) = 0 := by
        ext
        simp [σ₀]
      rw [hz, map_zero]
    simp [htr0] at h01

private def prodDiagEnd (p : ℚ × ℚ) : Module.End ℚ (Fin 2 → ℚ) where
  toFun x i := if i = 0 then p.1 * x 0 else p.2 * x 1
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private def prodDiagAlgHom : (ℚ × ℚ) →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ) where
  toFun := prodDiagEnd
  map_one' := by ext x i; fin_cases i <;> simp [prodDiagEnd]
  map_mul' p q := by ext x i; fin_cases i <;> simp [prodDiagEnd] <;> ring
  map_zero' := by ext x i; fin_cases i <;> simp [prodDiagEnd]
  map_add' p q := by ext x i; fin_cases i <;> simp [prodDiagEnd] <;> ring
  commutes' r := by
    ext x i
    fin_cases i <;> simp [prodDiagEnd, Algebra.algebraMap_eq_smul_one]

private theorem trace_prodDiagAlgHom (p : ℚ × ℚ) :
    LinearMap.trace ℚ (Fin 2 → ℚ) (prodDiagAlgHom p) = p.1 + p.2 := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2))]
  simp [Matrix.trace, Fin.sum_univ_two, prodDiagAlgHom, prodDiagEnd]

/-- Separation of homological and numerical kernels under alternating signs: on `A = ℚ × ℚ` with
`V 0 = (Fin 2 → ℚ)`, `V 1 = (Fin 1 → ℚ)`, `σ 0 (a, b) = diag(a, b)`, `σ 1 (a, b) = b • id`, weights
`w 0 = 1`, `w 1 = -1`, and `τ (a, b) = a`, `(σ, w)` realizes `τ`, the joint homological kernel
`⨅ i, RingHom.ker (σ i)` is `⊥`, whereas `τ.traceRadical _ ≠ ⊥`, and the quotient
`A ⧸ τ.traceRadical _` is both nontrivial and semisimple. -/
private theorem homological_ker_strict_lt_traceRadical_witness :
    let d : Fin 2 → ℕ := ![2, 1]
    ∃ (σ : ∀ i : Fin 2, (ℚ × ℚ) →ₐ[ℚ] Module.End ℚ (Fin (d i) → ℚ))
      (τ : (ℚ × ℚ) →ₗ[ℚ] ℚ)
      (hreal : IsWeightedTraceRealization σ (fun i : Fin 2 ↦ (-1 : ℚ) ^ (i : ℕ)) τ),
      (∀ p : ℚ × ℚ, τ p = p.1) ∧
      (⨅ i, RingHom.ker (σ i).toRingHom : Ideal (ℚ × ℚ)) = ⊥ ∧
      τ.traceRadical hreal.mul_comm ≠ ⊥ ∧
      Nontrivial ((ℚ × ℚ) ⧸ τ.traceRadical hreal.mul_comm) ∧
      IsSemisimpleRing ((ℚ × ℚ) ⧸ τ.traceRadical hreal.mul_comm) := by
  dsimp only
  let σ₁ : (ℚ × ℚ) →ₐ[ℚ] Module.End ℚ (Fin 1 → ℚ) :=
    (Algebra.ofId ℚ (Module.End ℚ (Fin 1 → ℚ))).comp (AlgHom.snd ℚ ℚ ℚ)
  have htr₁ : ∀ p : ℚ × ℚ, LinearMap.trace ℚ (Fin 1 → ℚ) (σ₁ p) = p.2 := by
    intro p
    have heq : σ₁ p = p.2 • (1 : Module.End ℚ (Fin 1 → ℚ)) := by
      simp [σ₁, Algebra.algebraMap_eq_smul_one]
    rw [heq, map_smul, LinearMap.trace_one, Module.finrank_fin_fun, Nat.cast_one,
      smul_eq_mul, mul_one]
  let σ : ∀ i : Fin 2, (ℚ × ℚ) →ₐ[ℚ] Module.End ℚ (Fin (![2, 1] i) → ℚ) :=
    Fin.cases prodDiagAlgHom (Fin.cases σ₁ fun j ↦ Fin.elim0 j)
  let τ : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
  have hreal : IsWeightedTraceRealization σ (fun i : Fin 2 ↦ (-1 : ℚ) ^ (i : ℕ)) τ := by
    intro p
    rw [Fin.sum_univ_two]
    change p.1 = (-1 : ℚ) ^ 0 * LinearMap.trace ℚ (Fin 2 → ℚ) (prodDiagAlgHom p) +
      (-1 : ℚ) ^ 1 * LinearMap.trace ℚ (Fin 1 → ℚ) (σ₁ p)
    rw [trace_prodDiagAlgHom, htr₁]
    ring
  refine ⟨σ, τ, hreal, fun _ ↦ rfl, ?_, ?_, ?_, hreal.isSemisimpleRing_quotient⟩
  · rw [eq_bot_iff]
    intro p hp
    rw [Ideal.mem_iInf] at hp
    have hp0 : prodDiagAlgHom p = 0 := RingHom.mem_ker.mp (hp 0)
    have ha : p.1 = 0 := by
      have happ := congrFun (LinearMap.congr_fun hp0 ![1, 0]) 0
      simpa [prodDiagAlgHom, prodDiagEnd] using happ
    have hb : p.2 = 0 := by
      have happ := congrFun (LinearMap.congr_fun hp0 ![0, 1]) 1
      simpa [prodDiagAlgHom, prodDiagEnd] using happ
    exact Prod.ext ha hb
  · intro hbot
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ τ.traceRadical hreal.mul_comm := by
      rw [LinearMap.mem_traceRadical]
      intro y
      simp [τ]
    rw [hbot, Submodule.mem_bot] at hmem
    have h10 : (1 : ℚ) = 0 := congrArg Prod.snd hmem
    exact one_ne_zero h10
  · exact nontrivial_quotient_traceRadical hreal.mul_comm (by simp [τ])

private def dualUpperEnd (z : DualNumber ℚ) : Module.End ℚ (Fin 2 → ℚ) where
  toFun x i := if i = 0 then z.fst * x 0 + z.snd * x 1 else z.fst * x 1
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private def dualUpperAlgHom : DualNumber ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ) where
  toFun := dualUpperEnd
  map_one' := by ext x i; fin_cases i <;> simp [dualUpperEnd]
  map_mul' z₁ z₂ := by ext x i; fin_cases i <;> simp [dualUpperEnd] <;> ring
  map_zero' := by ext x i; fin_cases i <;> simp [dualUpperEnd]
  map_add' z₁ z₂ := by ext x i; fin_cases i <;> simp [dualUpperEnd] <;> ring
  commutes' r := by
    ext x i
    fin_cases i <;> simp [dualUpperEnd, Algebra.algebraMap_eq_smul_one]

private theorem trace_dualUpperAlgHom (z : DualNumber ℚ) :
    LinearMap.trace ℚ (Fin 2 → ℚ) (dualUpperAlgHom z) = 2 * z.fst := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2))]
  simp [Matrix.trace, Fin.sum_univ_two, dualUpperAlgHom, dualUpperEnd, two_mul]

/-- Non-semisimple source algebra witness: `DualNumber ℚ` (`ℚ[ε]`, `ε ^ 2 = 0`) embeds faithfully
into `Module.End ℚ (Fin 2 → ℚ)` as upper-triangular matrices `[[a, b], [0, a]]` with trace
`τ (a + b ε) = 2 * a`. Although `DualNumber ℚ` is not semisimple (`ε ≠ 0` spans a nilpotent ideal),
its trace-radical quotient `(DualNumber ℚ) ⧸ τ.traceRadical _` is both nontrivial and semisimple. -/
private theorem dualNumber_non_semisimple_traceRadical_semisimple_witness :
    ∃ (σ : Fin 1 → DualNumber ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ))
      (τ : DualNumber ℚ →ₗ[ℚ] ℚ)
      (hreal : IsWeightedTraceRealization σ (fun _ ↦ (1 : ℚ)) τ),
      Function.Injective (σ 0) ∧
      ¬ IsSemisimpleRing (DualNumber ℚ) ∧
      Nontrivial (DualNumber ℚ ⧸ τ.traceRadical hreal.mul_comm) ∧
      IsSemisimpleRing (DualNumber ℚ ⧸ τ.traceRadical hreal.mul_comm) := by
  let τ : DualNumber ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun z ↦ 2 * z.fst
      map_add' := fun z₁ z₂ ↦ by simp [mul_add]
      map_smul' := fun c z ↦ by simp [mul_left_comm] }
  have hreal :
      IsWeightedTraceRealization (fun _ : Fin 1 ↦ dualUpperAlgHom)
        (fun _ ↦ (1 : ℚ)) τ := by
    intro z
    simp [τ, trace_dualUpperAlgHom]
  refine ⟨fun _ ↦ dualUpperAlgHom, τ, hreal, ?_, ?_, ?_, hreal.isSemisimpleRing_quotient⟩
  · intro z₁ z₂ hz
    have hz' : dualUpperAlgHom z₁ = dualUpperAlgHom z₂ := hz
    have hfst : z₁.fst = z₂.fst := by
      have happ := congrFun (LinearMap.congr_fun hz' ![1, 0]) 0
      simpa [dualUpperAlgHom, dualUpperEnd] using happ
    have hsnd : z₁.snd = z₂.snd := by
      have happ := congrFun (LinearMap.congr_fun hz' ![0, 1]) 0
      simpa [dualUpperAlgHom, dualUpperEnd] using happ
    exact TrivSqZeroExt.ext hfst hsnd
  · intro hss
    let I : Ideal (DualNumber ℚ) := Ideal.span {(ε : DualNumber ℚ)}
    have hnil : ∀ x ∈ I, IsNilpotent x := by
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      refine ⟨2, ?_⟩
      rw [(commute_eps_left y).mul_pow, eps_pow_two, zero_mul]
    have hbot : I = ⊥ := Submodule.eq_bot_of_forall_isNilpotent hnil
    have hmem : (ε : DualNumber ℚ) ∈ I := Ideal.mem_span_singleton_self _
    rw [hbot, Submodule.mem_bot] at hmem
    have h10 : (1 : ℚ) = 0 := by simpa using congrArg TrivSqZeroExt.snd hmem
    exact one_ne_zero h10
  · exact nontrivial_quotient_traceRadical hreal.mul_comm (by simp [τ])

end PaperLib.AlgebraicGeometry

end
