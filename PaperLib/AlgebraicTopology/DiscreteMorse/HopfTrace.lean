module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Trajectories
public import Mathlib.LinearAlgebra.Basis.Exact
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-!
# Combinatorial Hopf Trace Formula via Discrete Morse Theory

This module develops the basis-replacement lemmas, standard coordinate inner product, signed
incidence helpers, discrete Morse basis $\widetilde{S}_q^{(V)}$ of $C_q(K; R)$, and the
vanishing of critical-chain boundaries on up-paired cells on finite simplicial complexes equipped
with a gradient discrete vector field over any commutative ring `R`.

Given a finite simplicial complex `K` with linearly ordered vertices and a gradient vector field
`V`, every chain module $C_q(K; R)$ splits into critical, up-paired, and down-paired simplices.
Replacing critical simplices $\sigma$ by their critical chains $\overrightarrow{\sigma}^{(V)}$ and
up-paired simplices $\alpha$ by $\partial_q(V(\alpha))$ (ordered topologically via the acyclicity
of `V`) yields a new $R$-basis $\widetilde{S}_q^{(V)}$ of $C_q(K; R)$. The cycle reduction lemma,
critical boundary formula, co-critical duality, trace cancellation, and combinatorial Hopf trace
formula are proved in `PaperLib.AlgebraicTopology.DiscreteMorse.HopfTraceFormula`.

## Main declarations

- `Module.Basis.replace`, `Module.Basis.replaceList`: single and iterated basis replacement
  lemmas for free modules over a commutative ring `R`.
- `PreAbstractSimplicialComplex.FormanVectorField.innerProd`: standard coordinate inner product
  on `TauCeti.OrderedSimplicialChain K R q`.
- `PreAbstractSimplicialComplex.FormanVectorField.upCell`,
  `PreAbstractSimplicialComplex.FormanVectorField.downCell`,
  `PreAbstractSimplicialComplex.FormanVectorField.upTilde`,
  `PreAbstractSimplicialComplex.FormanVectorField.upList`: up/down pairing maps,
  $\widetilde{\alpha} = \partial(V(\alpha))$, and topological ordering of up-paired cells.
- `PreAbstractSimplicialComplex.FormanVectorField.critBasis`,
  `PreAbstractSimplicialComplex.FormanVectorField.morseBasis`: intermediate critical basis and
  the full discrete Morse basis $\widetilde{S}_q^{(V)}$ of $C_q(K; R)$.
- `PreAbstractSimplicialComplex.FormanVectorField.boundary_criticalChain_apply_upSet`:
  vanishing of $(\partial_q(\overrightarrow{\tau}^{(V)}))_\alpha$ on up-paired simplices $\alpha$.

## References

* Sajal Mukherjee, Pritam Chandra Pramanik, *Combinatorial degree version of a generalized
  $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*, arXiv:2511.10319 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset

namespace Module.Basis

section BasisReplace

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Basis replacement theorem**: given a basis `b : Module.Basis ι R M`, an index `i₀ : ι`,
and a vector `ξ : M` whose `i₀`-th coordinate `u = (b.repr ξ) i₀` is a unit `u : Rˣ`,
replacing `b i₀` by `ξ` yields a new `Module.Basis ι R M`. -/
def replace [DecidableEq ι] (b : Module.Basis ι R M) (i₀ : ι) (ξ : M) (u : Rˣ)
    (hu : b.repr ξ i₀ = u) : Module.Basis ι R M :=
  let fwd : M →ₗ[R] M := LinearMap.id + (b.coord i₀).smulRight (ξ - b i₀)
  let bwd : M →ₗ[R] M := LinearMap.id + (b.coord i₀).smulRight (((u⁻¹ : Rˣ) : R) • (b i₀ - ξ))
  have hfwd_self : fwd (b i₀) = ξ := by
    simp [fwd, Module.Basis.coord_apply]
  have hfwd_ne : ∀ {i}, i ≠ i₀ → fwd (b i) = b i := fun {i} hi => by
    simp [fwd, Module.Basis.coord_apply, hi]
  have hbwd_xi : bwd ξ = b i₀ := by
    simp only [bwd, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, hu, smul_smul, Units.mul_inv, one_smul]
    abel
  have hbwd_ne : ∀ {i}, i ≠ i₀ → bwd (b i) = b i := fun {i} hi => by
    simp [bwd, Module.Basis.coord_apply, hi]
  have hleft : bwd.comp fwd = LinearMap.id := by
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hi : i = i₀
    · subst hi; rw [hfwd_self, hbwd_xi]
    · rw [hfwd_ne hi, hbwd_ne hi]
  have hright : fwd.comp bwd = LinearMap.id := by
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hi : i = i₀
    · subst hi
      calc fwd (bwd (b i))
          = fwd (b i + ((u⁻¹ : Rˣ) : R) • (b i - ξ)) := by
              simp [bwd, Module.Basis.coord_apply]
        _ = fwd (b i) + ((u⁻¹ : Rˣ) : R) • (fwd (b i) - fwd ξ) := by
              rw [map_add, map_smul, map_sub]
        _ = ξ + ((u⁻¹ : Rˣ) : R) • (ξ - (ξ + (u : R) • (ξ - b i))) := by
              have hfwd_xi : fwd ξ = ξ + (u : R) • (ξ - b i) := by
                simp [fwd, Module.Basis.coord_apply, hu]
              rw [hfwd_self, hfwd_xi]
        _ = ξ + ((u⁻¹ : Rˣ) : R) • (-((u : R) • (ξ - b i))) := by
              rw [sub_add_cancel_left]
        _ = ξ - (((u⁻¹ : Rˣ) : R) * (u : R)) • (ξ - b i) := by
              rw [smul_neg, ← smul_smul, ← sub_eq_add_neg]
        _ = b i := by
              rw [Units.inv_mul, one_smul]; abel
    · rw [hbwd_ne hi, hfwd_ne hi]
  b.map (LinearEquiv.ofLinearMap fwd bwd hright hleft)

@[simp]
theorem replace_apply [DecidableEq ι] (b : Module.Basis ι R M) (i₀ : ι) (ξ : M) (u : Rˣ)
    (hu : b.repr ξ i₀ = u) (i : ι) :
    b.replace i₀ ξ u hu i = if i = i₀ then ξ else b i := by
  simp only [replace, Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap,
    LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases hi : i = i₀
  · subst hi; rw [ite_eq_left rfl, Finsupp.single_eq_same, one_smul, add_sub_cancel]
  · rw [ite_eq_right hi, Finsupp.single_apply, ite_eq_right (Ne.symm hi), zero_smul, add_zero]

/-- Coordinate of any vector `x` at the replaced index `i₀` in `Module.Basis.replace`. -/
theorem replace_repr_self [DecidableEq ι] (b : Module.Basis ι R M) (i₀ : ι) (ξ : M)
    (u : Rˣ) (hu : b.repr ξ i₀ = u) (x : M) :
    (b.replace i₀ ξ u hu).repr x i₀ = ((u⁻¹ : Rˣ) : R) * b.repr x i₀ := by
  simp only [replace, Module.Basis.map_repr, LinearEquiv.trans_apply]
  change (b.repr (x + (b.repr x i₀) • (((u⁻¹ : Rˣ) : R) • (b i₀ - ξ)))) i₀ =
      ((u⁻¹ : Rˣ) : R) * b.repr x i₀
  simp only [map_add, map_smul, map_sub, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    hu, smul_eq_mul, Units.inv_mul, mul_sub, mul_one]
  ring

/-- Coordinate of any vector `x` at an unreplaced index `i ≠ i₀` in `Module.Basis.replace`. -/
theorem replace_repr_ne [DecidableEq ι] (b : Module.Basis ι R M) (i₀ : ι) (ξ : M)
    (u : Rˣ) (hu : b.repr ξ i₀ = u) (x : M) {i : ι} (hi : i ≠ i₀) :
    (b.replace i₀ ξ u hu).repr x i =
      b.repr x i - b.repr x i₀ * ((u⁻¹ : Rˣ) : R) * b.repr ξ i := by
  simp only [replace, Module.Basis.map_repr, LinearEquiv.trans_apply]
  change (b.repr (x + (b.repr x i₀) • (((u⁻¹ : Rˣ) : R) • (b i₀ - ξ)))) i =
      b.repr x i - b.repr x i₀ * ((u⁻¹ : Rˣ) : R) * b.repr ξ i
  simp only [map_add, map_smul, map_sub, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Module.Basis.repr_self, Finsupp.single_apply,
    ite_eq_right hi, zero_sub, smul_eq_mul]
  ring

end BasisReplace

end Module.Basis

namespace PreAbstractSimplicialComplex.FormanVectorField

open _root_.AbstractSimplicialComplex

section InnerProd

variable {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}

/-- Standard basis inner product `⟨x, y⟩ = ∑ c, x c * y c` on `OrderedSimplicialChain K R q`. -/
def innerProd (R : Type*) [Semiring R] {q : ℕ}
    (x y : TauCeti.OrderedSimplicialChain K R q) : R :=
  x.sum fun c a => a * y c

theorem innerProd_def (R : Type*) [Semiring R] {q : ℕ}
    (x y : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R x y = x.sum fun c a => a * y c := rfl

theorem innerProd_eq_sum_fintype (R : Type*) [Semiring R]
    {q : ℕ} [Fintype (K.RealizationCell q)] (x y : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R x y = ∑ c : K.RealizationCell q, x c * y c := by
  classical
  rw [innerProd_def, Finsupp.sum_fintype]
  intro _; rw [zero_mul]

@[simp]
theorem innerProd_single_left (R : Type*) [Semiring R]
    {q : ℕ} (c : K.RealizationCell q) (a : R) (y : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R (Finsupp.single c a) y = a * y c := by
  rw [innerProd_def, Finsupp.sum_single_index (zero_mul _)]

@[simp]
theorem innerProd_single_right (R : Type*) [Semiring R]
    {q : ℕ} (x : TauCeti.OrderedSimplicialChain K R q) (c : K.RealizationCell q) (a : R) :
    innerProd R x (Finsupp.single c a) = x c * a := by
  classical
  rw [innerProd_def, Finsupp.sum]
  by_cases hc : c ∈ x.support
  · rw [Finset.sum_eq_single c
      (fun d _ hdc => by simp [hdc.symm])
      (fun h => False.elim (h hc)), Finsupp.single_eq_same]
  · rw [Finsupp.notMem_support_iff.mp hc, zero_mul]
    exact Finset.sum_eq_zero fun d hd => by
      have hdc : c ≠ d := fun h => hc (h ▸ hd)
      simp [hdc]

theorem innerProd_add_left (R : Type*) [Semiring R]
    {q : ℕ} (x₁ x₂ y : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R (x₁ + x₂) y = innerProd R x₁ y + innerProd R x₂ y := by
  classical
  unfold innerProd
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem innerProd_smul_left (R : Type*) [Semiring R]
    {q : ℕ} (r : R) (x y : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R (r • x) y = r * innerProd R x y := by
  classical
  unfold innerProd
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only; rw [smul_eq_mul, mul_assoc]

theorem innerProd_sum_left (R : Type*) [Semiring R]
    {q : ℕ} {κ : Type*} (s : Finset κ) (f : κ → TauCeti.OrderedSimplicialChain K R q)
    (y : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R (∑ i ∈ s, f i) y = ∑ i ∈ s, innerProd R (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, innerProd_add_left, ih, Finset.sum_insert has]

theorem innerProd_add_right (R : Type*) [Semiring R]
    {q : ℕ} (x y₁ y₂ : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R x (y₁ + y₂) = innerProd R x y₁ + innerProd R x y₂ := by
  classical
  unfold innerProd
  simp only [Finsupp.sum, add_apply, mul_add, Finset.sum_add_distrib]

theorem innerProd_smul_right (R : Type*) [CommSemiring R]
    {q : ℕ} (x : TauCeti.OrderedSimplicialChain K R q) (r : R)
    (y : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R x (r • y) = r * innerProd R x y := by
  classical
  unfold innerProd
  simp only [Finsupp.sum, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

theorem innerProd_sum_right (R : Type*) [Semiring R]
    {q : ℕ} {κ : Type*} (s : Finset κ) (x : TauCeti.OrderedSimplicialChain K R q)
    (f : κ → TauCeti.OrderedSimplicialChain K R q) :
    innerProd R x (∑ i ∈ s, f i) = ∑ i ∈ s, innerProd R x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, innerProd_add_right, ih, Finset.sum_insert has]

theorem innerProd_comm (R : Type*) [CommSemiring R] {q : ℕ}
    (x y : TauCeti.OrderedSimplicialChain K R q) :
    innerProd R x y = innerProd R y x := by
  classical
  simp only [innerProd_def, Finsupp.sum]
  calc ∑ c ∈ x.support, x c * y c
      = ∑ c ∈ x.support ∪ y.support, x c * y c :=
          Finset.sum_subset (Finset.subset_union_left (s₂ := y.support)) fun c _ hc => by
            rw [Finsupp.notMem_support_iff.mp hc, zero_mul]
    _ = ∑ c ∈ x.support ∪ y.support, y c * x c :=
          Finset.sum_congr rfl fun c _ => mul_comm _ _
    _ = ∑ c ∈ y.support, y c * x c :=
          (Finset.sum_subset (Finset.subset_union_right (s₁ := x.support)) fun c _ hc => by
            rw [Finsupp.notMem_support_iff.mp hc, zero_mul]).symm

end InnerProd

section BoundaryHelpers

variable {ι : Type*} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}

theorem boundary_single_apply_incidence (R : Type*) [Ring R] {q : ℕ}
    (c : K.RealizationCell (q + 1)) (d : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain.boundary R q (Finsupp.single c 1) d =
      K.incidence R c.val.val d.val.val := by
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
    K.incidence_eq_boundaryCell R c d]

theorem boundary_apply_eq_sum_incidence (R : Type*) [Ring R] {q : ℕ}
    (z : TauCeti.OrderedSimplicialChain K R (q + 1))
    (d : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain.boundary R q z d =
      z.sum fun c a => a * K.incidence R c.val.val d.val.val := by
  classical
  conv_lhs => rw [← z.sum_single]
  rw [map_finsuppSum, Finsupp.sum, sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, smul_apply, smul_eq_mul,
    boundary_single_apply_incidence]

end BoundaryHelpers

end PreAbstractSimplicialComplex.FormanVectorField

namespace Module.Basis

section BasisReplaceList

variable {κ R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq κ]

/-- Iterated basis replacement along a duplicate-free list `l : List κ`, replacing each `i ∈ l`
by `ξ i` whenever `(b.repr (ξ i)) i = u i` and `ξ i` has zero `b`-coordinate at all earlier
entries `j ∈ l` (`l.idxOf j < l.idxOf i`). -/
def replaceList (b : Module.Basis κ R M) :
    (l : List κ) → (ξ : κ → M) → (u : κ → Rˣ) →
    l.Nodup →
    (∀ i ∈ l, b.repr (ξ i) i = u i) →
    (∀ i ∈ l, ∀ j ∈ l, l.idxOf j < l.idxOf i → b.repr (ξ i) j = 0) →
    Module.Basis κ R M
  | [], _, _, _, _, _ => b
  | a :: t, ξ, u, hnodup, hdiag, hzero =>
    let b' := b.replace a (ξ a) (u a) (hdiag a List.mem_cons_self)
    have hnodup_t : t.Nodup := (List.nodup_cons.mp hnodup).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnodup).1
    have hrepr_t_in : ∀ i ∈ t, ∀ j ∈ t, b'.repr (ξ i) j = b.repr (ξ i) j := by
      intro i hi j hj
      have hja : j ≠ a := fun h => ha_not_t (h ▸ hj)
      have hia : i ≠ a := fun h => ha_not_t (h ▸ hi)
      rw [Module.Basis.replace_repr_ne b a (ξ a) (u a) (hdiag a List.mem_cons_self) (ξ i) hja]
      have hxia : b.repr (ξ i) a = 0 := hzero i (List.mem_cons_of_mem a hi) a
        List.mem_cons_self (by simp [List.idxOf_cons_ne _ hia.symm])
      rw [hxia, zero_mul, zero_mul, sub_zero]
    have hdiag' : ∀ i ∈ t, b'.repr (ξ i) i = u i := fun i hi =>
      (hrepr_t_in i hi i hi).trans (hdiag i (List.mem_cons_of_mem a hi))
    have hzero' : ∀ i ∈ t, ∀ j ∈ t, t.idxOf j < t.idxOf i → b'.repr (ξ i) j = 0 := by
      intro i hi j hj hlt
      rw [hrepr_t_in i hi j hj]
      refine hzero i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) ?_
      have hja : j ≠ a := fun h => ha_not_t (h ▸ hj)
      have hia : i ≠ a := fun h => ha_not_t (h ▸ hi)
      rw [List.idxOf_cons_ne _ hja.symm, List.idxOf_cons_ne _ hia.symm]
      omega
    b'.replaceList t ξ u hnodup_t hdiag' hzero'

@[simp]
theorem replaceList_apply (b : Module.Basis κ R M) :
    ∀ (l : List κ) (ξ : κ → M) (u : κ → Rˣ) (hn : l.Nodup)
      (hd : ∀ i ∈ l, b.repr (ξ i) i = u i)
      (hz : ∀ i ∈ l, ∀ j ∈ l, l.idxOf j < l.idxOf i → b.repr (ξ i) j = 0)
      (i : κ),
      b.replaceList l ξ u hn hd hz i = if i ∈ l then ξ i else b i
  | [], _, _, _, _, _, i => by simp [replaceList]
  | a :: t, ξ, u, hnodup, hdiag, hzero, i => by
    dsimp only [replaceList]
    rw [replaceList_apply]
    by_cases hit : i ∈ t
    · have hi_mem : i ∈ a :: t := List.mem_cons_of_mem a hit
      rw [ite_eq_left hit, ite_eq_left hi_mem]
    · rw [ite_eq_right hit, Module.Basis.replace_apply]
      by_cases hia : i = a
      · subst hia; simp
      · have hi_not : i ∉ a :: t := by simp [hia, hit]
        rw [ite_eq_right hia, ite_eq_right hi_not]

/-- Coordinate invariance for `Module.Basis.replaceList` at an index `k ∉ l` whenever every
replacement vector `ξ i` (`i ∈ l`) has zero `b`-coordinate at `k`. -/
theorem replaceList_repr_of_zero (b : Module.Basis κ R M) :
    ∀ (l : List κ) (ξ : κ → M) (u : κ → Rˣ) (hn : l.Nodup)
      (hd : ∀ i ∈ l, b.repr (ξ i) i = u i)
      (hz : ∀ i ∈ l, ∀ j ∈ l, l.idxOf j < l.idxOf i → b.repr (ξ i) j = 0)
      (x : M) {k : κ}, k ∉ l → (∀ i ∈ l, b.repr (ξ i) k = 0) →
      (b.replaceList l ξ u hn hd hz).repr x k = b.repr x k
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | a :: t, ξ, u, hnodup, hdiag, hzero, x, k, hknot, hkzero => by
    dsimp only [replaceList]
    have hka : k ≠ a := fun h => hknot (h ▸ List.mem_cons_self)
    have hkt : k ∉ t := fun h => hknot (List.mem_cons_of_mem a h)
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnodup).1
    have hzero_t : ∀ i ∈ t, (b.replace a (ξ a) (u a)
        (hdiag a List.mem_cons_self)).repr (ξ i) k = 0 := by
      intro i hi
      have hia : i ≠ a := fun h => ha_not_t (h ▸ hi)
      rw [Module.Basis.replace_repr_ne b a (ξ a) (u a) (hdiag a List.mem_cons_self) (ξ i) hka]
      have hxia : b.repr (ξ i) a = 0 := hzero i (List.mem_cons_of_mem a hi) a
        List.mem_cons_self (by simp [List.idxOf_cons_ne _ hia.symm])
      rw [hxia, zero_mul, zero_mul, sub_zero]
      exact hkzero i (List.mem_cons_of_mem a hi)
    rw [replaceList_repr_of_zero _ t ξ u _ _ _ x hkt hzero_t,
      Module.Basis.replace_repr_ne b a (ξ a) (u a) (hdiag a List.mem_cons_self) x hka,
      hkzero a List.mem_cons_self, mul_zero, sub_zero]

end BasisReplaceList

end Module.Basis

namespace PreAbstractSimplicialComplex.FormanVectorField

open _root_.AbstractSimplicialComplex

section MorseBasis

variable {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}

theorem finite_realizationCell_of_finite
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) (q : ℕ) :
    Finite (K.RealizationCell q) := by
  have : Finite K.faces := hfin
  refine Finite.of_injective (fun c : K.RealizationCell q => c.val)
    fun _ _ h => Subtype.ext h

/-- For a cell `c : K.RealizationCell q` whose face lies in `V.upSet`, the canonical partner
`(q + 1)`-cell `V(c)`. -/
def upCell (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {q : ℕ} {c : K.RealizationCell q} (hc : c.val.val ∈ V.upSet) :
    K.RealizationCell (q + 1) :=
  let τ := (V.existsUnique_pairUp hc).choose
  have hτ : (c.val.val, τ) ∈ V.pairs := (V.existsUnique_pairUp hc).choose_spec.1
  ⟨⟨τ, V.upper_mem hτ⟩, by
    have hcard := V.card_add_one_of_mem hτ
    have hc2 := c.property
    change τ.card = (q + 1) + 1
    omega⟩

theorem upCell_paired (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {q : ℕ} {c : K.RealizationCell q} (hc : c.val.val ∈ V.upSet) :
    (c.val.val, (upCell V hc).val.val) ∈ V.pairs :=
  (V.existsUnique_pairUp hc).choose_spec.1

theorem upCell_eq_iff (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {q : ℕ} {c : K.RealizationCell q} (hc : c.val.val ∈ V.upSet)
    {τ : Finset ι} : (upCell V hc).val.val = τ ↔ (c.val.val, τ) ∈ V.pairs :=
  ⟨fun h => h ▸ upCell_paired V hc, fun h => V.pairUp_unique (upCell_paired V hc) h⟩

section WithLinearOrder

variable [LinearOrder ι]

/-- The boundary `∂(V(α))` of the partner `(q + 1)`-cell of an up-paired `q`-cell `α`
(denoted $\widetilde{\alpha}$). -/
def upTilde (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (R : Type*) [Ring R] {q : ℕ} (c : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain K R q := by
  classical
  exact if hc : c.val.val ∈ V.upSet then
    TauCeti.OrderedSimplicialChain.boundary R q (Finsupp.single (upCell V hc) 1)
  else 0

theorem upTilde_apply_of_mem (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {R : Type*} [Ring R] {q : ℕ} {c : K.RealizationCell q}
    (hc : c.val.val ∈ V.upSet) (d : K.RealizationCell q) :
    upTilde V R c d = K.incidence R (upCell V hc).val.val d.val.val := by
  classical
  simp only [upTilde, dite_eq_left hc, boundary_single_apply_incidence]

theorem upTilde_apply_self (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (R : Type*) [Ring R] {q : ℕ} {c : K.RealizationCell q}
    (hc : c.val.val ∈ V.upSet) :
    IsUnit (upTilde V R c c) := by
  rw [upTilde_apply_of_mem V hc c]
  have hsq := K.incidence_sq_eq_one R (upCell V hc).val.property c.val.property
    (V.ssubset_of_mem (upCell_paired V hc)) (by rw [(upCell V hc).property, c.property])
  exact ⟨⟨K.incidence R (upCell V hc).val.val c.val.val, K.incidence R
      (upCell V hc).val.val c.val.val,
    hsq, hsq⟩, rfl⟩

/-- Concatenate two co-`V`-trajectories whenever `Q₁.term = Q₂.init`. -/
def CoVTrajectory.trans {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {q : ℕ} (Q₁ Q₂ : V.CoVTrajectory q) (h : Q₁.term = Q₂.init) :
    V.CoVTrajectory q where
  len := Q₁.len + Q₂.len
  beta i := if hi : (i : ℕ) ≤ Q₁.len then Q₁.beta ⟨i, Nat.lt_succ_of_le hi⟩
    else Q₂.beta ⟨i - Q₁.len, by have := i.isLt; omega⟩
  tau := Fin.addCases Q₁.tau Q₂.tau
  beta_mem i := by split_ifs <;> [exact Q₁.beta_mem _; exact Q₂.beta_mem _]
  tau_mem i := by
    induction i using Fin.addCases with
    | left j => simp only [Fin.addCases_left]; exact Q₁.tau_mem j
    | right j => simp only [Fin.addCases_right]; exact Q₂.tau_mem j
  paired i := by
    induction i using Fin.addCases with
    | left j =>
      have := j.isLt; simp only [Fin.addCases_left, Fin.val_castAdd, Fin.val_succ]
      split_ifs with hle
      · rw [show (⟨(j : ℕ) + 1, Nat.lt_succ_of_le hle⟩ : Fin (Q₁.len + 1)) = j.succ from rfl]
        exact Q₁.paired j
      · omega
    | right j =>
      have := j.isLt; simp only [Fin.addCases_right, Fin.val_natAdd, Fin.val_succ]
      split_ifs with hle
      · omega
      · rw [show (⟨Q₁.len + (j : ℕ) + 1 - Q₁.len, by omega⟩ : Fin (Q₂.len + 1)) = j.succ from
          Fin.ext (by simp only [Fin.val_succ]; omega)]
        exact Q₂.paired j
  facet i := by
    induction i using Fin.addCases with
    | left j =>
      have := j.isLt; simp only [Fin.addCases_left, Fin.val_castSucc, Fin.val_castAdd]
      split_ifs with hle
      · rw [show (⟨(j : ℕ), Nat.lt_succ_of_le hle⟩ : Fin (Q₁.len + 1)) = j.castSucc from rfl]
        exact Q₁.facet j
      · omega
    | right j =>
      have := j.isLt; simp only [Fin.addCases_right, Fin.val_castSucc, Fin.val_natAdd]
      split_ifs with hle
      · have hj0 : (j : ℕ) = 0 := by omega
        have heq1 : Q₁.beta ⟨Q₁.len + (j : ℕ), Nat.lt_succ_of_le hle⟩ = Q₁.term :=
          congrArg Q₁.beta (Fin.ext (by simp [hj0]))
        have heq2 : Q₂.init = Q₂.beta j.castSucc := congrArg Q₂.beta (Fin.ext (by simp [hj0]))
        rw [heq1, h, heq2]; exact Q₂.facet j
      · rw [show (⟨Q₁.len + (j : ℕ) - Q₁.len, by omega⟩ : Fin (Q₂.len + 1)) = j.castSucc from
          Fin.ext (by simp only [Fin.val_castSucc]; omega)]
        exact Q₂.facet j
  ne_step i := by
    induction i using Fin.addCases with
    | left j =>
      have := j.isLt; simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_succ]
      split_ifs with h1 h2
      · rw [show (⟨(j : ℕ), Nat.lt_succ_of_le h1⟩ : Fin (Q₁.len + 1)) = j.castSucc from rfl,
          show (⟨(j : ℕ) + 1, Nat.lt_succ_of_le h2⟩ : Fin (Q₁.len + 1)) = j.succ from rfl]
        exact Q₁.ne_step j
      · omega
      · omega
      · omega
    | right j =>
      have := j.isLt; simp only [Fin.val_castSucc, Fin.val_natAdd, Fin.val_succ]
      split_ifs with h1 h2
      · omega
      · have hj0 : (j : ℕ) = 0 := by omega
        have heq1 : Q₁.beta ⟨Q₁.len + (j : ℕ), Nat.lt_succ_of_le h1⟩ = Q₁.term :=
          congrArg Q₁.beta (Fin.ext (by simp [hj0]))
        have heq2 : Q₂.init = Q₂.beta j.castSucc := congrArg Q₂.beta (Fin.ext (by simp [hj0]))
        rw [heq1, h, heq2,
          show (⟨Q₁.len + (j : ℕ) + 1 - Q₁.len, by omega⟩ : Fin (Q₂.len + 1)) = j.succ from
            Fin.ext (by simp only [Fin.val_succ]; omega)]
        exact Q₂.ne_step j
      · omega
      · rw [show (⟨Q₁.len + (j : ℕ) - Q₁.len, by omega⟩ : Fin (Q₂.len + 1)) = j.castSucc from
            Fin.ext (by simp only [Fin.val_castSucc]; omega),
          show (⟨Q₁.len + (j : ℕ) + 1 - Q₁.len, by omega⟩ : Fin (Q₂.len + 1)) = j.succ from
            Fin.ext (by simp only [Fin.val_succ]; omega)]
        exact Q₂.ne_step j

@[simp] theorem CoVTrajectory.trans_len
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q₁ Q₂ : V.CoVTrajectory q) (h : Q₁.term = Q₂.init) :
    (CoVTrajectory.trans Q₁ Q₂ h).len = Q₁.len + Q₂.len := rfl

theorem CoVTrajectory.trans_init
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q₁ Q₂ : V.CoVTrajectory q) (h : Q₁.term = Q₂.init) :
    (CoVTrajectory.trans Q₁ Q₂ h).init = Q₁.init := by
  simp [CoVTrajectory.init, CoVTrajectory.trans]

theorem CoVTrajectory.trans_term
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q₁ Q₂ : V.CoVTrajectory q) (h : Q₁.term = Q₂.init) :
    (CoVTrajectory.trans Q₁ Q₂ h).term = Q₂.term := by
  rw [CoVTrajectory.term_def, CoVTrajectory.term_def]
  change (if hi : (Fin.last (Q₁.len + Q₂.len) : ℕ) ≤ Q₁.len then
      Q₁.beta ⟨Fin.last (Q₁.len + Q₂.len), Nat.lt_succ_of_le hi⟩
    else Q₂.beta ⟨(Fin.last (Q₁.len + Q₂.len) : ℕ) - Q₁.len, by
      have := (Fin.last (Q₁.len + Q₂.len)).isLt; omega⟩) = Q₂.beta (Fin.last Q₂.len)
  simp only [Fin.val_last]
  split_ifs with hle
  · have h2 : Q₂.len = 0 := by omega
    rw [show (⟨Q₁.len + Q₂.len, Nat.lt_succ_of_le hle⟩ : Fin (Q₁.len + 1)) = Fin.last Q₁.len from
      Fin.ext (by simp [h2])]
    exact h.trans (CoVTrajectory.init_eq_term_of_len_zero h2)
  · exact congrArg Q₂.beta (Fin.ext (by simp only [Fin.val_last]; omega))

/-- Topological ordering of up-paired `q`-cells of a gradient vector field: there exists a
duplicate-free list `l` enumerating `{c : K.RealizationCell q | c.1.1 ∈ V.upSet}` such that
whenever `c₁ ⊂ V(c₂)` with `c₁ ≠ c₂`, `c₂` precedes `c₁` in `l` (`l.idxOf c₂ < l.idxOf c₁`),
matching the upper-triangularity condition needed for sequential basis replacement. -/
theorem IsGradient.exists_upCell_list {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) (q : ℕ) :
    ∃ l : List (K.RealizationCell q), l.Nodup ∧
      (∀ c : K.RealizationCell q, c ∈ l ↔ c.val.val ∈ V.upSet) ∧
      ∀ ⦃c₁ c₂ : K.RealizationCell q⦄ (_ : c₁ ∈ l) (_ : c₂ ∈ l)
        (hup₂ : c₂.val.val ∈ V.upSet), c₁.val.val ⊂ (upCell V hup₂).val.val →
        c₁ ≠ c₂ → l.idxOf c₂ < l.idxOf c₁ := by
  classical
  let U := {c : K.RealizationCell q // c.val.val ∈ V.upSet}
  have : Finite (K.RealizationCell q) := finite_realizationCell_of_finite hfin q
  have : Finite U := Subtype.finite
  have : Fintype U := Fintype.ofFinite U
  -- We orient `ltRel a b` to mean `∃ Q, 0 < Q.len ∧ Q.init = b.1.1 ∧ Q.term = a.1.1`,
  -- so if `c₁ ⊂ V(c₂)` (`Q` from `c₁` to `c₂`), then `ltRel u₂ u₁`, hence `u₂` precedes `u₁`!
  let ltRel (a b : U) : Prop :=
    ∃ Q : V.CoVTrajectory q, 0 < Q.len ∧ Q.init = b.val.val ∧ Q.term = a.val.val
  let leRel (a b : U) : Prop := a = b ∨ ltRel a b
  have hlt_trans : ∀ {a b c : U}, ltRel a b → ltRel b c → ltRel a c := by
    rintro a b c ⟨Q₁, h1, hi1, ht1⟩ ⟨Q₂, h2, hi2, ht2⟩
    exact ⟨CoVTrajectory.trans Q₂ Q₁ (ht2.trans hi1.symm), Nat.add_pos_left h2 _,
      (CoVTrajectory.trans_init Q₂ Q₁ _).trans hi2,
      (CoVTrajectory.trans_term Q₂ Q₁ _).trans ht1⟩
  have hlt_irrefl : ∀ a : U, ¬ ltRel a a := by
    rintro a ⟨Q, hpos, hi, ht⟩
    exact hgrad.no_closed_coVTrajectory Q hpos (ht.trans hi.symm)
  have _hpo : IsPartialOrder U leRel :=
    { refl := fun _ => Or.inl rfl
      trans := by
        rintro a b c (rfl | hab) (rfl | hbc)
        · exact Or.inl rfl
        · exact Or.inr hbc
        · exact Or.inr hab
        · exact Or.inr (hlt_trans hab hbc)
      antisymm := by
        rintro a b (rfl | hab) hba
        · rfl
        · rcases hba with hba | hba
          · exact hba.symm
          · exact (hlt_irrefl a (hlt_trans hab hba)).elim }
  obtain ⟨lin, hlin, hle_lin⟩ := extend_partialOrder leRel
  have : Std.Refl lin := ⟨hlin.toIsPartialOrder.toIsPreorder.toRefl.refl⟩
  have : IsTrans U lin := hlin.toIsPartialOrder.toIsPreorder.toIsTrans
  have : Std.Antisymm lin := ⟨hlin.toIsPartialOrder.toAntisymm.antisymm⟩
  have : Std.Total lin := ⟨hlin.toTotal.total⟩
  let lu : List U := (Finset.univ : Finset U).sort lin
  refine ⟨lu.map Subtype.val, ?_, ?_, ?_⟩
  · exact (Finset.sort_nodup (Finset.univ : Finset U) lin).map Subtype.val_injective
  · intro c
    simp only [lu, List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hc => ⟨⟨c, hc⟩, rfl⟩⟩
  · intro c₁ c₂ hc₁ _ hup₂ hsub hne
    have hc₁_up : c₁.val.val ∈ V.upSet := by
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hc₁; exact ha ▸ a.property
    let u₁ : U := ⟨c₁, hc₁_up⟩
    let u₂ : U := ⟨c₂, hup₂⟩
    have hmem₁ : u₁ ∈ lu := (Finset.mem_sort lin).mpr (Finset.mem_univ _)
    have hmem₂ : u₂ ∈ lu := (Finset.mem_sort lin).mpr (Finset.mem_univ _)
    have hlt_u : ltRel u₂ u₁ := by
      refine ⟨{
        len := 1
        beta := fun i => if (i : ℕ) = 0 then c₁.val.val else c₂.val.val
        tau := fun _ => (upCell V hup₂).val.val
        beta_mem := fun i => by
          rcases i with ⟨_ | k, hk⟩
          · exact ⟨c₁.val.property, c₁.property⟩
          · have : k = 0 := by omega
            subst this; exact ⟨c₂.val.property, c₂.property⟩
        tau_mem := fun _ => ⟨(upCell V hup₂).val.property, (upCell V hup₂).property⟩
        paired := fun _ => upCell_paired V hup₂
        facet := fun i => by rw [Fin.eq_zero i]; exact hsub
        ne_step := fun i => by
          rw [Fin.eq_zero i]
          exact fun heq => hne (Subtype.ext (Subtype.ext heq))
      }, zero_lt_one, rfl, rfl⟩
    have hlin_u : lin u₂ u₁ := hle_lin u₂ u₁ (Or.inr hlt_u)
    have hne_u : u₂ ≠ u₁ := fun h => hne (congrArg Subtype.val h).symm
    have hsorted : lu.Pairwise lin := Finset.pairwise_sort (Finset.univ : Finset U) lin
    have hlt_idx_lu : lu.idxOf u₂ < lu.idxOf u₁ := by
      by_contra hnot
      have hge : lu.idxOf u₁ ≤ lu.idxOf u₂ := Nat.le_of_not_lt hnot
      have hne_idx : lu.idxOf u₁ ≠ lu.idxOf u₂ := by
        intro heq
        have hlt1' : lu.idxOf u₁ < lu.length := List.idxOf_lt_length_iff.mpr hmem₁
        have hlt2' : lu.idxOf u₂ < lu.length := List.idxOf_lt_length_iff.mpr hmem₂
        have heq_el := List.getElem_idxOf hlt2'
        have heq_el₁ := List.getElem_idxOf hlt1'
        have hget_eq : lu[lu.idxOf u₁]'hlt1' = lu[lu.idxOf u₂]'hlt2' := by congr 1
        exact hne_u (heq_el.symm.trans (hget_eq.symm.trans heq_el₁))
      have hlt_idx : lu.idxOf u₁ < lu.idxOf u₂ := lt_of_le_of_ne hge hne_idx
      have hlin_rev : lin u₁ u₂ := by
        have hp := List.pairwise_iff_getElem.mp hsorted
        have h12 := hp (lu.idxOf u₁) (lu.idxOf u₂)
          (List.idxOf_lt_length_iff.mpr hmem₁) (List.idxOf_lt_length_iff.mpr hmem₂) hlt_idx
        rwa [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem₁),
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem₂)] at h12
      exact hne_u (hlin.toIsPartialOrder.toAntisymm.antisymm u₂ u₁ hlin_u hlin_rev)
    have hlt1 : lu.idxOf u₁ < lu.length := List.idxOf_lt_length_iff.mpr hmem₁
    have hlt2 : lu.idxOf u₂ < lu.length := List.idxOf_lt_length_iff.mpr hmem₂
    have hnodup_map : (lu.map Subtype.val).Nodup :=
      (Finset.sort_nodup _ lin).map Subtype.val_injective
    have hidx_map : ∀ u : U, u ∈ lu → (lu.map Subtype.val).idxOf u.val = lu.idxOf u := by
      intro u hu
      have hlt_u_map : (lu.map Subtype.val).idxOf u.val < (lu.map Subtype.val).length :=
        List.idxOf_lt_length_iff.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
      have hlt_u_lu : lu.idxOf u < lu.length := List.idxOf_lt_length_iff.mpr hu
      have hget_map := List.getElem_idxOf hlt_u_map
      have hget_lu : (lu.map Subtype.val)[lu.idxOf u]'(by simpa) = u.val := by
        simp [List.getElem_idxOf hlt_u_lu]
      exact hnodup_map.getElem_inj_iff.mp (hget_map.trans hget_lu.symm)
    rw [hidx_map u₁ hmem₁, hidx_map u₂ hmem₂]
    exact hlt_idx_lu

/-- The canonical topologically sorted list of up-paired `q`-cells. -/
def upList (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (q : ℕ) : List (K.RealizationCell q) :=
  (IsGradient.exists_upCell_list hgrad hfin q).choose

theorem upList_nodup (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) (q : ℕ) :
    (upList V hgrad hfin q).Nodup :=
  (IsGradient.exists_upCell_list hgrad hfin q).choose_spec.1

theorem mem_upList_iff (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) (q : ℕ)
    (c : K.RealizationCell q) :
    c ∈ upList V hgrad hfin q ↔ c.val.val ∈ V.upSet :=
  (IsGradient.exists_upCell_list hgrad hfin q).choose_spec.2.1 c

theorem upList_idxOf_lt (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) (q : ℕ)
    {c₁ c₂ : K.RealizationCell q} (hc₁ : c₁ ∈ upList V hgrad hfin q)
    (hc₂ : c₂ ∈ upList V hgrad hfin q) (hup₂ : c₂.val.val ∈ V.upSet)
    (hsub : c₁.val.val ⊂ (upCell V hup₂).val.val) (hne : c₁ ≠ c₂) :
    (upList V hgrad hfin q).idxOf c₂ < (upList V hgrad hfin q).idxOf c₁ :=
  (IsGradient.exists_upCell_list hgrad hfin q).choose_spec.2.2 hc₁ hc₂ hup₂ hsub hne

/-- The intermediate basis `B₁` obtained from the standard cell basis by replacing each critical
`q`-cell `σ` with its critical chain `V.criticalChain hgrad hfin R q σ`. -/
def critBasis (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] (q : ℕ) :
    Module.Basis (K.RealizationCell q) R (TauCeti.OrderedSimplicialChain K R q) := by
  classical
  have : Finite (K.RealizationCell q) := finite_realizationCell_of_finite hfin q
  have : Fintype (K.RealizationCell q) := Fintype.ofFinite _
  let l : List (K.RealizationCell q) :=
    (Finset.univ.filter (fun c : K.RealizationCell q => V.IsCritical c.val.val)).toList
  let b0 : Module.Basis (K.RealizationCell q) R (TauCeti.OrderedSimplicialChain K R q) :=
    Finsupp.basisSingleOne
  refine b0.replaceList l (fun c => V.criticalChain hgrad hfin R q c.val.val) (fun _ => 1)
    (Finset.nodup_toList _) ?_ ?_
  · intro c hc
    rw [Finset.mem_toList, Finset.mem_filter] at hc
    change V.criticalChain hgrad hfin R q c.val.val c = (1 : R)
    rw [show c = (⟨⟨c.val.val, hc.2.1⟩, c.property⟩ : K.RealizationCell q) from Subtype.ext
        (Subtype.ext rfl)]
    exact V.criticalChain_apply_self hgrad hfin R hc.2 c.property
  · intro c hc d hd hlt
    rw [Finset.mem_toList, Finset.mem_filter] at hc hd
    change V.criticalChain hgrad hfin R q c.val.val d = 0
    by_contra hnz
    have hsupp := V.criticalChain_support_subset hgrad hfin R (Finsupp.mem_support_iff.mpr hnz)
    rcases hsupp with heq | hdown
    · have hcd : d = c := Subtype.ext (Subtype.ext heq)
      subst hcd; omega
    · exact V.not_isDownPaired_of_isCritical hd.2 hdown

@[simp]
theorem critBasis_apply (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] (q : ℕ) (c : K.RealizationCell q)
    [Decidable (V.IsCritical c.val.val)] :
    critBasis V hgrad hfin R q c =
      if V.IsCritical c.val.val then V.criticalChain hgrad hfin R q c.val.val
      else Finsupp.single c 1 := by
  classical
  have : Finite (K.RealizationCell q) := finite_realizationCell_of_finite hfin q
  have : Fintype (K.RealizationCell q) := Fintype.ofFinite _
  unfold critBasis
  rw [Module.Basis.replaceList_apply]
  by_cases hcrit : V.IsCritical c.val.val <;>
    simp [Finset.mem_toList, Finset.mem_filter, Finsupp.coe_basisSingleOne, hcrit]

/-- Coordinate invariance of `critBasis` at any cell `c` outside `critSet ∪ downSet`. -/
theorem critBasis_repr_of_not_crit_not_down
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} (x : TauCeti.OrderedSimplicialChain K R q)
    {c : K.RealizationCell q} (hnc : ¬ V.IsCritical c.val.val) (hnd : c.val.val ∉ V.downSet) :
    (critBasis V hgrad hfin R q).repr x c = x c := by
  classical
  have : Finite (K.RealizationCell q) := finite_realizationCell_of_finite hfin q
  have : Fintype (K.RealizationCell q) := Fintype.ofFinite _
  unfold critBasis
  rw [Module.Basis.replaceList_repr_of_zero]
  · rfl
  · simp [hnc]
  · intro d hd
    rw [Finset.mem_toList, Finset.mem_filter] at hd
    change V.criticalChain hgrad hfin R q d.val.val c = 0
    by_contra hnz
    rcases V.criticalChain_support_subset hgrad hfin R (Finsupp.mem_support_iff.mpr hnz) with
      heq | hdown
    · exact hnc (heq ▸ hd.2)
    · exact hnd hdown

/-- The **discrete Morse basis** $\widetilde{S}_q^{(V)}$ of $C_q(K; R)$: critical cells `σ` are
replaced by `σ⃗^(V)`, up-paired cells `α` by `∂(V(α))`, and down-paired cells `β` remain
unchanged. -/
def morseBasis (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] (q : ℕ) :
    Module.Basis (K.RealizationCell q) R (TauCeti.OrderedSimplicialChain K R q) := by
  classical
  let l := upList V hgrad hfin q
  let u : K.RealizationCell q → Rˣ := fun c =>
    if hc : c.val.val ∈ V.upSet then (upTilde_apply_self V R hc).unit else 1
  refine (critBasis V hgrad hfin R q).replaceList l (upTilde V R) u
    (upList_nodup V hgrad hfin q) ?_ ?_
  · intro c hc
    have hup : c.val.val ∈ V.upSet := (mem_upList_iff V hgrad hfin q c).mp hc
    have hnc : ¬ V.IsCritical c.val.val := fun hcr => V.not_isUpPaired_of_isCritical hcr hup
    have hnd : c.val.val ∉ V.downSet := fun hdn => V.not_isDownPaired_of_isUpPaired hup hdn
    rw [critBasis_repr_of_not_crit_not_down V hgrad hfin R _ hnc hnd]
    simp only [u, dite_eq_left hup]
    rfl
  · intro c hc d hd hlt
    have hupc : c.val.val ∈ V.upSet := (mem_upList_iff V hgrad hfin q c).mp hc
    have hupd : d.val.val ∈ V.upSet := (mem_upList_iff V hgrad hfin q d).mp hd
    have hndc : ¬ V.IsCritical d.val.val := fun hcr => V.not_isUpPaired_of_isCritical hcr hupd
    have hndd : d.val.val ∉ V.downSet := fun hdn => V.not_isDownPaired_of_isUpPaired hupd hdn
    rw [critBasis_repr_of_not_crit_not_down V hgrad hfin R _ hndc hndd,
      upTilde_apply_of_mem V hupc d]
    by_cases hsub : d.val.val ⊂ (upCell V hupc).val.val
    · have hne : d ≠ c := fun heq => by subst heq; exact absurd hlt (lt_irrefl _)
      have hlt' : (upList V hgrad hfin q).idxOf c < (upList V hgrad hfin q).idxOf d :=
        upList_idxOf_lt V hgrad hfin q hd hc hupc hsub hne
      have hbeq_ext : ∀ (b₁ b₂ : BEq (K.RealizationCell q)),
          (∀ x y, b₁.beq x y = b₂.beq x y) → b₁ = b₂ := by
        rintro ⟨f₁⟩ ⟨f₂⟩ h; congr 1; funext x y; exact h x y
      have hbeq_eq : (instBEqOfDecidableEq : BEq (K.RealizationCell q)) = Subtype.instBEq := by
        refine hbeq_ext _ _ fun a b => ?_
        by_cases h : a = b
        · subst h; simp
        · have ha : a.val ≠ b.val := fun h' => h (Subtype.ext h')
          change decide (a = b) = (a.val == b.val)
          simp [h, ha]
      have hlt_l : @List.idxOf _ Subtype.instBEq d l < @List.idxOf _ Subtype.instBEq c l := by
        rw [← hbeq_eq]; exact hlt
      exfalso; exact absurd hlt' (Nat.not_lt.mpr (le_of_lt hlt_l))
    · exact K.incidence_eq_zero_of_not_ssubset R hsub

@[simp]
theorem morseBasis_apply (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] (q : ℕ) (c : K.RealizationCell q)
    [Decidable (V.IsCritical c.val.val)] [Decidable (c.val.val ∈ V.upSet)] :
    morseBasis V hgrad hfin R q c =
      if V.IsCritical c.val.val then V.criticalChain hgrad hfin R q c.val.val
      else if c.val.val ∈ V.upSet then upTilde V R c
      else Finsupp.single c 1 := by
  classical
  unfold morseBasis
  rw [Module.Basis.replaceList_apply]
  simp only [mem_upList_iff V hgrad hfin q c, critBasis_apply]
  by_cases hcrit : V.IsCritical c.val.val
  · have hnup : c.val.val ∉ V.upSet := fun h => V.not_isUpPaired_of_isCritical hcrit h
    rw [ite_eq_right hnup, ite_eq_left hcrit, ite_eq_left hcrit]
  · rw [ite_eq_right hcrit]
    by_cases hup : c.val.val ∈ V.upSet
    · rw [ite_eq_left hup]
      exact (ite_eq_right hcrit).symm
    · rw [ite_eq_right hup]
      exact (ite_eq_right hcrit).symm

section
omit [LinearOrder ι]

/-- For a cell `c : K.RealizationCell (q + 1)` whose face lies in `V.downSet`, the canonical
partner `q`-cell `V⁻¹(c)`. -/
def downCell (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {q : ℕ} {c : K.RealizationCell (q + 1)} (hc : c.val.val ∈ V.downSet) :
    K.RealizationCell q :=
  let α := (V.existsUnique_pairDown hc).choose
  have hne : α.Nonempty := (V.existsUnique_pairDown hc).choose_spec.1.1
  have hα : (α, c.val.val) ∈ V.pairs := (V.existsUnique_pairDown hc).choose_spec.1.2
  ⟨⟨α, (K.isRelLowerSet_faces c.val.property).2 (V.ssubset_of_mem hα).subset hne⟩, by
    have hcard := V.card_add_one_of_mem hα
    have hc2 := c.property
    change α.card = q + 1
    omega⟩

theorem downCell_paired (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {q : ℕ} {c : K.RealizationCell (q + 1)} (hc : c.val.val ∈ V.downSet) :
    ((downCell V hc).val.val, c.val.val) ∈ V.pairs :=
  (V.existsUnique_pairDown hc).choose_spec.1.2

theorem downCell_upSet (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {q : ℕ} {c : K.RealizationCell (q + 1)} (hc : c.val.val ∈ V.downSet) :
    (downCell V hc).val.val ∈ V.upSet :=
  ⟨(downCell V hc).val.property, c.val.val, downCell_paired V hc⟩

theorem upCell_downCell (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {q : ℕ} {c : K.RealizationCell (q + 1)} (hc : c.val.val ∈ V.downSet) :
    upCell V (downCell_upSet V hc) = c := by
  apply Subtype.ext; apply Subtype.ext
  exact V.pairUp_unique (upCell_paired V (downCell_upSet V hc)) (downCell_paired V hc)

theorem downCell_upCell (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    {q : ℕ} {c : K.RealizationCell q} (hc : c.val.val ∈ V.upSet) :
    downCell V ⟨(upCell V hc).val.property, c.val.val, (K.isRelLowerSet_faces c.val.property).1,
      upCell_paired V hc⟩ = c := by
  apply Subtype.ext; apply Subtype.ext
  exact V.pairDown_unique (downCell_paired V _) (upCell_paired V hc)

private theorem vTrajectory_take_snoc {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {q : ℕ} (P : V.VTrajectory (q + 1)) (hpos : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hαcard : α.card = q + 1)
    (hpair : (α, η) ∈ V.pairs) (hterm : P.term = η) :
    let idx : Fin P.len := ⟨P.len - 1, Nat.sub_lt hpos zero_lt_one⟩
    have hα_eq : P.alpha idx = α := by
      apply V.pairDown_unique
      · have hp := P.paired idx
        rw [show idx.succ = Fin.last P.len from
          Fin.ext (by simp only [Fin.val_last, Fin.val_succ, idx]; omega),
          ← VTrajectory.term_def, hterm] at hp
        exact hp
      · exact hpair
    have hfac : α ⊂ (P.take (P.len - 1) (Nat.sub_le P.len 1)).term := by
      rw [VTrajectory.take_term]
      have hb : P.beta ⟨P.len - 1, by omega⟩ = P.beta idx.castSucc := rfl
      rw [hb, ← hα_eq]; exact P.facet idx
    have hne : (P.take (P.len - 1) (Nat.sub_le P.len 1)).term ≠ η := by
      rw [VTrajectory.take_term, ← hterm, VTrajectory.term_def]
      have hsucc : Fin.last P.len = idx.succ :=
        Fin.ext (by simp only [Fin.val_last, Fin.val_succ, idx]; omega)
      rw [hsucc]
      exact P.ne_step idx
    (P.take (P.len - 1) (Nat.sub_le P.len 1)).snoc hα hαcard hpair hfac hne = P := by
  intro idx hα_eq hfac hne
  refine VTrajectory.ext (by simp only [VTrajectory.snoc_len, VTrajectory.take_len]; omega)
    fun i => ?_
  have hi := i.isLt
  simp only [VTrajectory.snoc_len, VTrajectory.take_len] at hi
  change (if h1 : (i : ℕ) ≤ P.len - 1 then
      P.beta ⟨i, by omega⟩
    else if h2 : (i : ℕ) - (P.len - 1) = 0 then
      (P.take (P.len - 1) (Nat.sub_le P.len 1)).term
    else η) = P.beta (Fin.cast _ i)
  split_ifs with h1 h2
  · exact congrArg P.beta (Fin.ext rfl)
  · omega
  · have heq : (i : ℕ) = P.len := by omega
    change η = P.beta (Fin.cast _ i)
    have hterm_eq : η = P.beta (Fin.last P.len) := hterm.symm.trans (VTrajectory.term_def P)
    refine hterm_eq.trans (congrArg P.beta (Fin.ext ?_))
    change P.len = (i : ℕ)
    exact heq.symm

private theorem vTrajectory_snoc_take {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {q : ℕ} (P : V.VTrajectory (q + 1)) {α η : Finset ι}
    (hα : α ∈ K) (hαcard : α.card = q + 1)
    (hpair : (α, η) ∈ V.pairs) (hfac : α ⊂ P.term) (hne : P.term ≠ η) :
    let P' := P.snoc hα hαcard hpair hfac hne
    P'.take (P'.len - 1) (Nat.sub_le P'.len 1) = P := by
  intro P'
  refine VTrajectory.ext (by simp only [VTrajectory.take_len, P', VTrajectory.snoc_len]; omega)
    fun i => ?_
  have hi := i.isLt
  simp only [VTrajectory.take_len, P', VTrajectory.snoc_len] at hi
  have hle : (i : ℕ) ≤ P.len := by omega
  change (if h : (i : ℕ) ≤ P.len then P.beta ⟨i, Nat.lt_succ_of_le h⟩ else
    if _ : (i : ℕ) - P.len = 0 then P.beta ⟨P.len, Nat.lt_succ_self P.len⟩ else η) =
    P.beta (Fin.cast _ i)
  rw [dite_eq_left hle]
  exact congrArg P.beta (Fin.ext rfl)

end

private theorem vTrajectory_snoc_weight {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {q : ℕ} (P : V.VTrajectory (q + 1)) {α η : Finset ι}
    (hα : α ∈ K) (hαcard : α.card = q + 1)
    (hpair : (α, η) ∈ V.pairs) (hfac : α ⊂ P.term) (hne : P.term ≠ η)
    (R : Type*) [Ring R] :
    (P.snoc hα hαcard hpair hfac hne).weight R =
      P.weight R * (- K.incidence R P.term α * K.incidence R η α) := by
  change (VTrajectory.trans P
    (VTrajectory.single (P.beta_mem _).1 (P.beta_mem _).2 hα hαcard hpair hfac hne) rfl).weight R =
    _
  rw [VTrajectory.weight_trans P _ rfl]
  congr 1
  have hprod : (∏ i : Fin 1,
      (-K.incidence ℤ (if (i.castSucc : ℕ) = 0 then P.term else η) α *
        K.incidence ℤ (if (i.succ : ℕ) = 0 then P.term else η) α)) =
      -K.incidence ℤ P.term α * K.incidence ℤ η α := by
    rw [Fintype.prod_unique]
    simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]
  change ((∏ i : Fin 1,
      (-K.incidence ℤ (if (i.castSucc : ℕ) = 0 then P.beta (Fin.last P.len) else η) α *
        K.incidence ℤ (if (i.succ : ℕ) = 0 then P.beta (Fin.last P.len) else η) α) : ℤ) : R) =
    _
  rw [← VTrajectory.term_def P, hprod, Int.cast_mul, Int.cast_neg, K.incidence_int_cast R,
    K.incidence_int_cast R]

/-- **Boundary vanishes on up-paired cells**: for any critical `(q + 1)`-face `τ` and any
up-paired `q`-cell `α`, `(∂(τ⃗^(V))) α = 0`. -/
theorem boundary_criticalChain_apply_upSet
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {τ : Finset ι}
    (hτ : V.IsCritical τ) (α : K.RealizationCell q) (hα : α.val.val ∈ V.upSet) :
    TauCeti.OrderedSimplicialChain.boundary R q
      (V.criticalChain hgrad hfin R (q + 1) τ) α = 0 := by
  classical
  have : Finite (V.VTrajectory (q + 1)) := hgrad.finite_vTrajectory hfin (q + 1)
  let _ := Fintype.ofFinite (V.VTrajectory (q + 1))
  rw [boundary_apply_eq_sum_incidence, Finsupp.sum]
  have hcc : ∀ c : K.RealizationCell (q + 1),
      V.criticalChain hgrad hfin R (q + 1) τ c =
        ∑ P : V.VTrajectory (q + 1) with P.init = τ ∧ P.term = c.val.val, P.weight R := by
    intro c
    change (∑ P : V.VTrajectory (q + 1) with P.init = τ,
      P.weight R • Finsupp.single P.termCell (1 : R)) c = _
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hi : P.init = τ
    · by_cases ht : P.term = c.val.val
      · have hce : P.termCell = c := Subtype.ext (Subtype.ext ht)
        rw [ite_eq_left hi, ite_eq_left ⟨hi, ht⟩, hce, Finsupp.single_eq_same, mul_one]
      · have hne : P.termCell ≠ c := fun h => ht (congrArg (fun x => x.val.val) h)
        rw [ite_eq_left hi, ite_eq_right (fun h => ht h.2), Finsupp.single_apply,
          ite_eq_right hne.symm, mul_zero]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1)]
  have : Finite (K.RealizationCell (q + 1)) := finite_realizationCell_of_finite hfin (q + 1)
  let _ := Fintype.ofFinite (K.RealizationCell (q + 1))
  calc (∑ c ∈ (V.criticalChain hgrad hfin R (q + 1) τ).support,
          V.criticalChain hgrad hfin R (q + 1) τ c * K.incidence R c.val.val α.val.val)
      = ∑ c : K.RealizationCell (q + 1),
          V.criticalChain hgrad hfin R (q + 1) τ c * K.incidence R c.val.val α.val.val := by
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          rw [Finsupp.notMem_support_iff.mp hc, zero_mul]
    _ = ∑ c : K.RealizationCell (q + 1),
          (∑ P : V.VTrajectory (q + 1) with P.init = τ ∧ P.term = c.val.val,
            P.weight R * K.incidence R c.val.val α.val.val) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hcc c, Finset.sum_mul]
    _ = ∑ P : V.VTrajectory (q + 1) with P.init = τ,
          P.weight R * K.incidence R P.term α.val.val := by
          rw [Finset.sum_filter]
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ => ?_
          by_cases hinit : P.init = τ
          · rw [ite_eq_left hinit]
            rw [Finset.sum_eq_single P.termCell]
            · have ht : P.term = P.termCell.val.val := rfl
              rw [ite_eq_left ⟨hinit, ht⟩]; rfl
            · intro c _ hne
              have hnt : P.term ≠ c.val.val := fun h => hne (Subtype.ext (Subtype.ext h.symm))
              rw [ite_eq_right (fun h => hnt h.2)]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          · rw [ite_eq_right hinit]
            exact Finset.sum_eq_zero fun c _ => ite_eq_right (fun h => hinit h.1)
    _ = ∑ P : V.VTrajectory (q + 1) with P.init = τ ∧ α.val.val ⊂ P.term,
          P.weight R * K.incidence R P.term α.val.val := by
          refine (Finset.sum_subset (fun P hP => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.1)
            fun P hP hnot => ?_).symm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hP hnot
          rw [K.incidence_eq_zero_of_not_ssubset R (hnot hP), mul_zero]
    _ = 0 := by
          let βcell := upCell V hα
          have hpair := upCell_paired V hα
          have hαcard : α.val.val.card = q + 1 := α.property
          have hsq := K.incidence_sq_eq_one R βcell.val.property α.val.property
            (V.ssubset_of_mem hpair) (by rw [βcell.property, α.property])
          let inv : V.VTrajectory (q + 1) → V.VTrajectory (q + 1) := fun P =>
            if P.term = βcell.val.val then
              if 0 < P.len then P.take (P.len - 1) (Nat.sub_le P.len 1) else P
            else
              if hfac : α.val.val ⊂ P.term then
                if hne : P.term ≠ βcell.val.val then
                  P.snoc α.val.property hαcard hpair hfac hne
                else P
              else P
          have hpos_of_term : ∀ P : V.VTrajectory (q + 1),
              P.init = τ → P.term = βcell.val.val → 0 < P.len := by
            intro P hinit hterm
            by_contra hz
            have hlen0 : P.len = 0 := by omega
            have hτβ : τ = βcell.val.val :=
              hinit.symm.trans ((VTrajectory.init_eq_term_of_len_zero hlen0).trans hterm)
            exact V.not_isDownPaired_of_isCritical (hτβ ▸ hτ)
              ⟨βcell.val.property, α.val.val, (K.isRelLowerSet_faces α.val.property).1, hpair⟩
          refine Finset.sum_involution (fun P _ => inv P) ?_ ?_ ?_ ?_
          · intro P hP
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
            dsimp only [inv]
            by_cases hterm : P.term = βcell.val.val
            · have hpos := hpos_of_term P hP.1 hterm
              rw [ite_eq_left hterm, ite_eq_left hpos]
              let P0 := P.take (P.len - 1) (Nat.sub_le P.len 1)
              let idx : Fin P.len := ⟨P.len - 1, Nat.sub_lt hpos zero_lt_one⟩
              have hα_eq : P.alpha idx = α.val.val := by
                apply V.pairDown_unique
                · have hp := P.paired idx
                  rw [show idx.succ = Fin.last P.len from
                    Fin.ext (by simp only [Fin.val_last, Fin.val_succ, idx]; omega),
                    ← VTrajectory.term_def, hterm] at hp
                  exact hp
                · exact hpair
              have hfac0 : α.val.val ⊂ P0.term := by
                rw [VTrajectory.take_term]
                have hb : P.beta ⟨P.len - 1, by omega⟩ = P.beta idx.castSucc := rfl
                rw [hb, ← hα_eq]; exact P.facet idx
              have hne0 : P0.term ≠ βcell.val.val := by
                rw [VTrajectory.take_term, ← hterm, VTrajectory.term_def]
                have hsucc : Fin.last P.len = idx.succ :=
                  Fin.ext (by simp only [Fin.val_last, Fin.val_succ, idx]; omega)
                rw [hsucc]
                exact P.ne_step idx
              have hsnoc_eq : P0.snoc α.val.property hαcard hpair hfac0 hne0 = P :=
                vTrajectory_take_snoc P hpos α.val.property hαcard hpair hterm
              have hwP : P.weight R =
                  P0.weight R *
                    (- K.incidence R P0.term α.val.val * K.incidence R βcell.val.val α.val.val) :=
                        by
                conv_lhs => rw [← hsnoc_eq]
                exact vTrajectory_snoc_weight P0 α.val.property hαcard hpair hfac0 hne0 R
              rw [hwP, hterm]
              calc P0.weight R * (-K.incidence R P0.term α.val.val * K.incidence R βcell.val.val
                  α.val.val) *
                      K.incidence R βcell.val.val α.val.val +
                          P0.weight R * K.incidence R P0.term α.val.val
                  = P0.weight R * (-K.incidence R P0.term α.val.val *
                      (K.incidence R βcell.val.val α.val.val * K.incidence R βcell.val.val
                          α.val.val)) +
                      P0.weight R * K.incidence R P0.term α.val.val := by ring
                _ = P0.weight R * (-K.incidence R P0.term α.val.val * 1) +
                      P0.weight R * K.incidence R P0.term α.val.val := by rw [hsq]
                _ = 0 := by ring
            · rw [ite_eq_right hterm, dite_eq_left hP.2, dite_eq_left hterm,
                VTrajectory.snoc_term,
                vTrajectory_snoc_weight P α.val.property hαcard hpair hP.2 hterm R]
              calc P.weight R * K.incidence R P.term α.val.val +
                      P.weight R * (-K.incidence R P.term α.val.val * K.incidence R βcell.val.val
                          α.val.val) *
                        K.incidence R βcell.val.val α.val.val
                  = P.weight R * K.incidence R P.term α.val.val + P.weight R *
                      (-K.incidence R P.term α.val.val *
                        (K.incidence R βcell.val.val α.val.val * K.incidence R βcell.val.val
                            α.val.val)) := by ring
                _ = P.weight R * K.incidence R P.term α.val.val +
                      P.weight R * (-K.incidence R P.term α.val.val * 1) := by rw [hsq]
                _ = 0 := by ring
          · intro P hP
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
            intro _ hinv
            dsimp only [inv] at hinv
            by_cases hterm : P.term = βcell.val.val
            · have hpos := hpos_of_term P hP.1 hterm
              rw [ite_eq_left hterm, ite_eq_left hpos] at hinv
              have := congrArg VTrajectory.len hinv
              simp [VTrajectory.take_len] at this
              omega
            · rw [ite_eq_right hterm, dite_eq_left hP.2, dite_eq_left hterm] at hinv
              have := congrArg VTrajectory.len hinv
              simp [VTrajectory.snoc_len] at this
          · intro P hP
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
            dsimp only [inv]
            by_cases hterm : P.term = βcell.val.val
            · have hpos := hpos_of_term P hP.1 hterm
              rw [ite_eq_left hterm, ite_eq_left hpos]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by rw [VTrajectory.take_init]; exact hP.1, ?_⟩
              let idx : Fin P.len := ⟨P.len - 1, Nat.sub_lt hpos zero_lt_one⟩
              have hα_eq : P.alpha idx = α.val.val := by
                apply V.pairDown_unique
                · have hp := P.paired idx
                  rw [show idx.succ = Fin.last P.len from
                    Fin.ext (by simp only [Fin.val_last, Fin.val_succ, idx]; omega),
                    ← VTrajectory.term_def, hterm] at hp
                  exact hp
                · exact hpair
              rw [VTrajectory.take_term]
              have hb : P.beta ⟨P.len - 1, by omega⟩ = P.beta idx.castSucc := rfl
              rw [hb, ← hα_eq]; exact P.facet idx
            · rw [ite_eq_right hterm, dite_eq_left hP.2, dite_eq_left hterm]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by rw [VTrajectory.snoc_init]; exact hP.1,
                by rw [VTrajectory.snoc_term]; exact V.ssubset_of_mem hpair⟩
          · intro P hP
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
            dsimp only [inv]
            by_cases hterm : P.term = βcell.val.val
            · have hpos := hpos_of_term P hP.1 hterm
              rw [ite_eq_left hterm, ite_eq_left hpos]
              let P0 := P.take (P.len - 1) (Nat.sub_le P.len 1)
              let idx : Fin P.len := ⟨P.len - 1, Nat.sub_lt hpos zero_lt_one⟩
              have hα_eq : P.alpha idx = α.val.val := by
                apply V.pairDown_unique
                · have hp := P.paired idx
                  rw [show idx.succ = Fin.last P.len from
                    Fin.ext (by simp only [Fin.val_last, Fin.val_succ, idx]; omega),
                    ← VTrajectory.term_def, hterm] at hp
                  exact hp
                · exact hpair
              have hfac0 : α.val.val ⊂ P0.term := by
                rw [VTrajectory.take_term]
                have hb : P.beta ⟨P.len - 1, by omega⟩ = P.beta idx.castSucc := rfl
                rw [hb, ← hα_eq]; exact P.facet idx
              have hne0 : P0.term ≠ βcell.val.val := by
                rw [VTrajectory.take_term, ← hterm, VTrajectory.term_def]
                have hsucc : Fin.last P.len = idx.succ :=
                  Fin.ext (by simp only [Fin.val_last, Fin.val_succ, idx]; omega)
                rw [hsucc]
                exact P.ne_step idx
              rw [ite_eq_right hne0, dite_eq_left hfac0, dite_eq_left hne0]
              exact vTrajectory_take_snoc P hpos α.val.property hαcard hpair hterm
            · rw [ite_eq_right hterm, dite_eq_left hP.2, dite_eq_left hterm]
              let P1 := P.snoc α.val.property hαcard hpair hP.2 hterm
              have ht1 : P1.term = βcell.val.val := VTrajectory.snoc_term ..
              have hp1 : 0 < P1.len := by simp [P1, VTrajectory.snoc_len]
              rw [ite_eq_left ht1, ite_eq_left hp1]
              exact vTrajectory_snoc_take P α.val.property hαcard hpair hP.2 hterm

end WithLinearOrder

end MorseBasis

end PreAbstractSimplicialComplex.FormanVectorField
