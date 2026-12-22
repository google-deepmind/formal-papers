module

public import PaperLib.Algebra.Cellular.WeakCellModule

/-!
# Simple Modules and Absolute Irreducibility for Weakened Cellular Algebras

Over an arbitrary field $K$ and partially ordered cell set $(\Lambda, \le)$, the simple left
modules of an associative $K$-algebra $A$ admitting an `Algebra.WeakCellularBasis` are classified
completely and irredundantly by the active cell locus $\Lambda_0 = \{\mu \in \Lambda :
\varphi_\mu \neq 0\}$, and every simple module is absolutely irreducible over $K$.

This module establishes:

1. **Vanishing of maximal-cell radicals over commutative rings**
   (`Algebra.WeakCellularBasis.cellRadical_eq_bot_of_isMax`): for any commutative ring $R$ and
   partial order $\Lambda$, if $\mu \in \Lambda$ is maximal, then $\mathrm{rad}(\varphi_\mu) = ⊥$.
2. **Absolute simplicity of nonzero radical quotients**
   (`Algebra.WeakCellularBasis.endAlgEquivSelf`,
   `Algebra.WeakCellularBasis.finrank_end_simpleQuotient_eq_one`): over any field $K$, whenever
   $\varphi_\mu \neq 0$, the canonical scalar homomorphism $K \to \mathrm{End}_A(L(\mu))$ is an
   isomorphism of $K$-algebras.
3. **Complete irredundant classification of simple modules**
   (`Algebra.WeakCellularBasis.exists_linearEquiv_simpleQuotient`,
   `Algebra.WeakCellularBasis.smul_eq_zero_of_not_le`,
   `Algebra.WeakCellularBasis.eq_of_nonempty_linearEquiv_simpleQuotient`,
   `Algebra.WeakCellularBasis.existsUnique_linearEquiv_simpleQuotient`): when $\Lambda$ is a finite
   partial order, every simple left $A$-module $S$ is $A$-linearly isomorphic to $L(\mu)$ for a
   unique $\mu \in \Lambda$ with $\varphi_\mu \neq 0$.

## Main declarations

* `Algebra.WeakCellularBasis.cellRadical_eq_bot_of_isMax`
* `Algebra.WeakCellularBasis.endAlgEquivSelf`,
  `Algebra.WeakCellularBasis.endAlgEquivSelf_symm_apply`,
  `Algebra.WeakCellularBasis.finrank_end_simpleQuotient_eq_one`
* `Algebra.WeakCellularBasis.exists_linearEquiv_simpleQuotient`
* `Algebra.WeakCellularBasis.smul_eq_zero_of_not_le`,
  `Algebra.WeakCellularBasis.smul_simpleQuotient_eq_zero_of_not_le`,
  `Algebra.WeakCellularBasis.exists_basis_smul_simpleQuotient_ne_zero`
* `Algebra.WeakCellularBasis.eq_of_nonempty_linearEquiv_simpleQuotient`
* `Algebra.WeakCellularBasis.existsUnique_linearEquiv_simpleQuotient`

## References

* Yanbo Li, *Radicals of symmetric cellular algebras*, arXiv:0911.3524 (2009) (source licensed
  under CC BY 3.0).
-/

public section

open Module Submodule
open scoped Matrix

namespace Algebra.WeakCellularBasis

section MaximalCell

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (c : WeakCellularBasis R A M)

/-- Over any commutative ring `R` and partial order `Λ`, the cell radical at a maximal element
`μ : Λ` vanishes (`c.cellRadical μ = ⊥`). -/
theorem cellRadical_eq_bot_of_isMax {μ : Λ} (hμ : IsMax μ) : c.cellRadical μ = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply (c.cellModuleEquiv μ).injective
  ext s
  rw [map_zero, Pi.zero_apply]
  let z : A := ∑ t : M μ, c.cellModuleEquiv μ x t • c.basis ⟨μ, s, t⟩
  have hcoord : c.basis.repr z ⟨μ, s, s⟩ = c.cellModuleEquiv μ x s := by
    simp only [z, map_sum, map_smul, Basis.repr_self, smul_apply, smul_eq_mul,
      sum_apply]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      simp [hts]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  have hmul : ∀ i : Σ ν, M ν × M ν, c.basis.repr (z * c.basis i) ⟨μ, s, s⟩ = 0 := by
    rintro ⟨ν, u, v⟩
    by_cases hν : ν = μ
    · subst hν
      have hdiff : z * c.basis ⟨ν, u, v⟩ -
          ∑ t : M ν, c.cellModuleEquiv ν x t •
            (c.gramMatrix ν t u • c.basis ⟨ν, s, v⟩) ∈ c.lowerSpan ν := by
        simp only [z, Finset.sum_mul, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub]
        exact sum_mem fun t _ ↦ smul_mem _ _ (c.basis_mul_basis_sub_mem ν s t u v)
      have hsum0 : (∑ t : M ν, c.cellModuleEquiv ν x t •
          (c.gramMatrix ν t u • c.basis ⟨ν, s, v⟩)) = 0 := by
        have hform : (∑ t : M ν, c.cellModuleEquiv ν x t * c.gramMatrix ν t u) = 0 := by
          have h0 := (c.mem_cellRadical ν x).mp hx (c.cellBasis ν u)
          simpa [cellForm_apply, dotProduct, Matrix.mulVec, Pi.single_apply, mul_comm] using h0
        simp only [smul_smul, ← Finset.sum_smul, hform, zero_smul]
      rw [hsum0, sub_zero] at hdiff
      exact c.mem_lowerSpan_iff.1 hdiff ⟨ν, s, s⟩ (lt_irrefl ν)
    · have hnotle : ¬ μ ≤ ν := fun hle ↦ hν (le_antisymm (hμ hle) hle)
      have hmem : z * c.basis ⟨ν, u, v⟩ ∈ c.upperSpan ν :=
        c.mul_mem_upperSpan z (c.basis_mem_upperSpan_self ν u v)
      exact c.mem_upperSpan_iff.1 hmem ⟨μ, s, s⟩ hnotle
  have hz_eq : z = (c.basis.repr 1).sum fun i r ↦ r • (z * c.basis i) := by
    have hmul1 : z = z * (1 : A) := (mul_one z).symm
    conv_lhs => rw [hmul1, ← c.basis.linearCombination_repr 1]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  rw [← hcoord]
  conv_lhs => rw [hz_eq]
  simp [Finsupp.sum, map_sum, map_smul, hmul]

end MaximalCell

section Field

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (c : WeakCellularBasis K A M)

/-- Over any field `K`, for each cell `μ` with `c.cellForm μ ≠ 0`, the endomorphism algebra
`Module.End A (c.SimpleQuotient μ)` is canonically isomorphic as a `K`-algebra to `K`; in
particular, `c.SimpleQuotient μ` is absolutely simple. -/
noncomputable def endAlgEquivSelf {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    Module.End A (c.SimpleQuotient μ) ≃ₐ[K] K :=
  let : IsSimpleModule A (c.SimpleQuotient μ) := (c.isSimpleModule_simpleQuotient_iff μ).mpr hμ
  have hG : c.gramMatrix μ ≠ 0 :=
    fun hG0 ↦ hμ ((c.cellForm_eq_zero_iff_gramMatrix_eq_zero μ).mpr hG0)
  (AlgEquiv.ofBijective (Algebra.ofId K (Module.End A (c.SimpleQuotient μ)))
    ⟨fun x y hxy ↦ by
      have : Nontrivial (c.SimpleQuotient μ) := IsSimpleModule.nontrivial A _
      obtain ⟨q, hq⟩ := exists_ne (0 : c.SimpleQuotient μ)
      have hfq := congrArg (fun g : Module.End A (c.SimpleQuotient μ) ↦ g q) hxy
      simp only [Algebra.ofId_apply, Module.algebraMap_end_apply] at hfq
      by_contra hne
      have h0 : (x - y) • q = 0 := by rw [sub_smul, hfq, sub_self]
      have h1 : q = 0 := by
        simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using congrArg ((x - y)⁻¹ • ·) h0
      exact hq h1,
    fun f ↦ by
      obtain ⟨s₀, t₀, hst⟩ : ∃ s₀ t₀ : M μ, c.gramMatrix μ s₀ t₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hG (by ext i j; exact h i j)
      have hts : c.gramMatrix μ t₀ s₀ ≠ 0 := by
        rwa [c.gramMatrix_symm μ t₀ s₀]
      let q : c.SimpleQuotient μ := Submodule.Quotient.mk (c.cellBasis μ s₀)
      have hq : q ≠ 0 := by
        intro h0
        rw [Submodule.Quotient.mk_eq_zero] at h0
        have hzero := (c.mem_cellRadical μ _).mp h0 (c.cellBasis μ t₀)
        simp [hst] at hzero
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (f q)
      let c₀ : K := c.cellForm μ (c.cellBasis μ t₀) y * (c.gramMatrix μ t₀ s₀)⁻¹
      refine ⟨c₀, LinearMap.ext fun v ↦ ?_⟩
      have hact : f (c.basis ⟨μ, s₀, t₀⟩ • q) = c.basis ⟨μ, s₀, t₀⟩ • f q := by
        simp [map_smul]
      have hlhs : c.basis ⟨μ, s₀, t₀⟩ • q = c.gramMatrix μ t₀ s₀ • q := by
        change Submodule.Quotient.mk (c.basis ⟨μ, s₀, t₀⟩ • c.cellBasis μ s₀) =
          Submodule.Quotient.mk (c.gramMatrix μ t₀ s₀ • c.cellBasis μ s₀)
        rw [c.basis_smul, cellForm_cellBasis]
      have hrhs : c.basis ⟨μ, s₀, t₀⟩ • f q = c.cellForm μ (c.cellBasis μ t₀) y • q := by
        rw [← hy]
        change Submodule.Quotient.mk (c.basis ⟨μ, s₀, t₀⟩ • y) =
          Submodule.Quotient.mk (c.cellForm μ (c.cellBasis μ t₀) y • c.cellBasis μ s₀)
        rw [c.basis_smul]
      rw [hlhs, hrhs] at hact
      have hmap : f (c.gramMatrix μ t₀ s₀ • q) = c.gramMatrix μ t₀ s₀ • f q := by
        have hsm1 : c.gramMatrix μ t₀ s₀ • q = (algebraMap K A (c.gramMatrix μ t₀ s₀)) • q :=
          (algebraMap_smul A (c.gramMatrix μ t₀ s₀) q).symm
        have hsm2 : c.gramMatrix μ t₀ s₀ • f q =
            (algebraMap K A (c.gramMatrix μ t₀ s₀)) • f q :=
          (algebraMap_smul A (c.gramMatrix μ t₀ s₀) (f q)).symm
        rw [hsm1, hsm2, f.map_smul]
      rw [hmap] at hact
      have hfq : f q = c₀ • q := by
        calc
          f q = (c.gramMatrix μ t₀ s₀)⁻¹ • (c.gramMatrix μ t₀ s₀ • f q) := by
                rw [smul_smul, inv_mul_cancel₀ hts, one_smul]
          _ = (c.gramMatrix μ t₀ s₀)⁻¹ • (c.cellForm μ (c.cellBasis μ t₀) y • q) := by
                rw [hact]
          _ = c₀ • q := by rw [smul_smul, mul_comm]
      have hker :
          LinearMap.ker (f - Algebra.ofId K (Module.End A (c.SimpleQuotient μ)) c₀) = ⊤ := by
        rcases (eq_bot_or_eq_top (LinearMap.ker
          (f - Algebra.ofId K (Module.End A (c.SimpleQuotient μ)) c₀))) with hbot | htop
        · exfalso
          have hmem :
              q ∈ LinearMap.ker (f - Algebra.ofId K (Module.End A (c.SimpleQuotient μ)) c₀) := by
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, hfq, Algebra.ofId_apply,
              Module.algebraMap_end_apply, sub_self]
          rw [hbot, Submodule.mem_bot] at hmem
          exact hq hmem
        · exact htop
      have hv :
          v ∈ LinearMap.ker (f - Algebra.ofId K (Module.End A (c.SimpleQuotient μ)) c₀) := by
        rw [hker]; exact Submodule.mem_top
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, Algebra.ofId_apply,
        Module.algebraMap_end_apply, sub_eq_zero] at hv
      exact hv.symm⟩).symm

/-- The inverse of `c.endAlgEquivSelf hμ` is the canonical scalar embedding `Algebra.ofId`. -/
@[simp]
theorem endAlgEquivSelf_symm_apply {μ : Λ} (hμ : c.cellForm μ ≠ 0) (k : K) :
    (c.endAlgEquivSelf hμ).symm k = Algebra.ofId K (Module.End A (c.SimpleQuotient μ)) k := (rfl)

/-- Every active simple quotient `c.SimpleQuotient μ` (`c.cellForm μ ≠ 0`) has `1`-dimensional
endomorphism algebra over `K`. -/
theorem finrank_end_simpleQuotient_eq_one {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    Module.finrank K (Module.End A (c.SimpleQuotient μ)) = 1 := by
  rw [(c.endAlgEquivSelf hμ).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- Completeness of `{L(μ) | c.cellForm μ ≠ 0}`: over a finite poset `Λ`, every simple left
`A`-module `S` is `A`-linearly isomorphic to `c.SimpleQuotient μ` for some `μ : Λ` with
`c.cellForm μ ≠ 0`. -/
theorem exists_linearEquiv_simpleQuotient [Finite Λ]
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ μ : Λ, c.cellForm μ ≠ 0 ∧ Nonempty (S ≃ₗ[A] c.SimpleQuotient μ) := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ
  let P : Λ → Prop := fun μ ↦ ∃ s t : M μ, ∃ v : S, c.basis ⟨μ, s, t⟩ • v ≠ 0
  have hPne : (Finset.univ.filter P).Nonempty := by
    have := IsSimpleModule.nontrivial A S
    obtain ⟨v, hv⟩ := exists_ne (0 : S)
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ i : Σ ν, M ν × M ν, c.basis i • v = 0 := by
      rintro ⟨ν, s, t⟩
      by_contra hnz
      have hmem : ν ∈ Finset.univ.filter P :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, t, v, hnz⟩
      rw [h] at hmem
      exact Finset.notMem_empty _ hmem
    have h1 : (1 : A) • v = 0 := by
      rw [← c.basis.linearCombination_repr 1, Finsupp.linearCombination_apply, Finsupp.sum,
        Finset.sum_smul]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Algebra.smul_def, mul_smul, hzero i, smul_zero]
    rw [one_smul] at h1
    exact hv h1
  obtain ⟨μ, hμ_mem⟩ := (Finset.univ.filter P).exists_minimal hPne
  obtain ⟨s₀, t₀, v₀, hv₀⟩ := (Finset.mem_filter.mp hμ_mem.prop).2
  have hlower : ∀ x ∈ c.lowerSpan μ, ∀ v : S, x • v = 0 := by
    intro x hx
    rw [c.lowerSpan_def] at hx
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨⟨ν, s, t⟩, hν : ν < μ, rfl⟩ := hy
      intro v
      by_contra hnz
      have hν_mem : ν ∈ Finset.univ.filter P :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, t, v, hnz⟩
      exact hμ_mem.not_lt hν_mem hν
    | zero => intro v; simp
    | add x y _ _ hx hy => intro v; simp [add_smul, hx v, hy v]
    | smul r x _ hx => intro v; rw [Algebra.smul_def, mul_smul, hx v, smul_zero]
  let : Module K S := Module.compHom S (algebraMap K A)
  let : IsScalarTower K A S := ⟨fun k a v ↦ by
    change ((k : K) • a) • v = (algebraMap K A k) • (a • v)
    rw [Algebra.smul_def, mul_smul]⟩
  let ψ0 : c.CellModule μ →ₗ[K] S :=
    (c.cellBasis μ).constr K fun s ↦ c.basis ⟨μ, s, t₀⟩ • v₀
  have hψ0_apply (s : M μ) : ψ0 (c.cellBasis μ s) = c.basis ⟨μ, s, t₀⟩ • v₀ :=
    Basis.constr_basis (c.cellBasis μ) K (fun s ↦ c.basis ⟨μ, s, t₀⟩ • v₀) s
  let ψ : c.CellModule μ →ₗ[A] S :=
    { toFun := ψ0
      map_add' := ψ0.map_add
      map_smul' := fun a x ↦ by
        change ψ0 (a • x) = a • ψ0 x
        rw [← (c.cellBasis μ).sum_repr x]
        simp only [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hx : a • ((c.cellBasis μ).repr x s • c.cellBasis μ s) =
            (c.cellBasis μ).repr x s • (a • c.cellBasis μ s) := smul_comm _ _ _
        have hlhs : ψ0 (a • ((c.cellBasis μ).repr x s • c.cellBasis μ s)) =
            (c.cellBasis μ).repr x s •
              (∑ u : M μ, c.cellRep μ a u s • (c.basis ⟨μ, u, t₀⟩ • v₀)) := by
          rw [hx, ψ0.map_smul, c.smul_cellBasis, map_sum]
          simp only [LinearMap.map_smul, hψ0_apply]
        have hrhs : a • ψ0 ((c.cellBasis μ).repr x s • c.cellBasis μ s) =
            (c.cellBasis μ).repr x s • (a • (c.basis ⟨μ, s, t₀⟩ • v₀)) := by
          rw [ψ0.map_smul, hψ0_apply, smul_comm]
        have hmod : a * c.basis ⟨μ, s, t₀⟩ -
            ∑ u, c.cellRep μ a u s • c.basis ⟨μ, u, t₀⟩ ∈ c.lowerSpan μ :=
          c.mul_basis_sub_sum_mem a μ s t₀
        have hkill := hlower _ hmod v₀
        rw [sub_smul, sub_eq_zero, mul_smul, Finset.sum_smul] at hkill
        simp only [smul_assoc] at hkill
        rw [hlhs, hrhs, ← hkill] }
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 (c.cellBasis μ s₀)
    change ψ0 (c.cellBasis μ s₀) = 0 at h1
    rw [hψ0_apply] at h1
    exact hv₀ h1
  have hψ_surj : Function.Surjective ψ := ψ.surjective_of_ne_zero hψ_ne
  obtain ⟨w, hw⟩ := hψ_surj v₀
  have hform_ne : c.cellForm μ ≠ 0 := by
    intro hf0
    have hact : c.basis ⟨μ, s₀, t₀⟩ • w = 0 := by
      rw [c.basis_smul, hf0]
      simp
    have h1 := congrArg ψ hact
    rw [map_smul, map_zero, hw] at h1
    exact hv₀ h1
  have hker_le : LinearMap.ker ψ ≤ c.cellRadical μ := by
    refine c.le_cellRadical_of_ne_top μ (LinearMap.ker ψ) fun htop ↦ hψ_ne ?_
    ext x
    have hx : x ∈ LinearMap.ker ψ := by rw [htop]; exact Submodule.mem_top
    simpa using hx
  have hker_coatom : IsCoatom (LinearMap.ker ψ) := by
    rw [← isSimpleModule_iff_isCoatom]
    exact IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
  have hrad_coatom : IsCoatom (c.cellRadical μ) := c.isCoatom_cellRadical μ hform_ne
  have hker_eq : LinearMap.ker ψ = c.cellRadical μ := by
    rcases eq_or_ne (LinearMap.ker ψ) (c.cellRadical μ) with h | hne
    · exact h
    · have hlt : LinearMap.ker ψ < c.cellRadical μ := lt_of_le_of_ne hker_le hne
      exact absurd (hker_coatom.2 _ hlt) hrad_coatom.1
  have e1 : c.SimpleQuotient μ ≃ₗ[A] (c.CellModule μ ⧸ LinearMap.ker ψ) :=
    Submodule.quotEquivOfEq (c.cellRadical μ) (LinearMap.ker ψ) hker_eq.symm
  have e2 : (c.CellModule μ ⧸ LinearMap.ker ψ) ≃ₗ[A] S :=
    LinearMap.quotKerEquivOfSurjective ψ hψ_surj
  exact ⟨μ, hform_ne, ⟨(e1.trans e2).symm⟩⟩

/-- Whenever `¬ ν ≤ μ`, the closed cell ideal `c.upperSpan μ` annihilates `c.CellModule ν`. -/
theorem smul_eq_zero_of_not_le {μ ν : Λ} (h : ¬ ν ≤ μ) {x : A} (hx : x ∈ c.upperSpan μ)
    (w : c.CellModule ν) : x • w = 0 := by
  have hrep : c.cellRep ν x = 0 := by
    ext a b
    rw [c.cellRep_apply, Matrix.zero_apply]
    have hmul : x * c.basis ⟨ν, b, b⟩ ∈ c.upperSpan μ := c.mem_upperSpan_mul _ hx
    exact c.mem_upperSpan_iff.1 hmul ⟨ν, a, b⟩ h
  apply (c.cellModuleEquiv ν).injective
  simp [hrep]

/-- Whenever `¬ ν ≤ μ`, the closed cell ideal `c.upperSpan μ` annihilates `c.SimpleQuotient ν`. -/
theorem smul_simpleQuotient_eq_zero_of_not_le {μ ν : Λ} (h : ¬ ν ≤ μ) {x : A}
    (hx : x ∈ c.upperSpan μ) (q : c.SimpleQuotient ν) : x • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H w =>
    change Submodule.Quotient.mk (x • w) = 0
    rw [c.smul_eq_zero_of_not_le h hx w, Submodule.Quotient.mk_zero]

/-- Whenever `c.cellForm μ ≠ 0`, some cellular basis element `C_{s,t}^μ` acts nontrivially on
`c.SimpleQuotient μ`. -/
theorem exists_basis_smul_simpleQuotient_ne_zero {μ : Λ} (hμ : c.cellForm μ ≠ 0) :
    ∃ s t : M μ, ∃ q : c.SimpleQuotient μ, c.basis ⟨μ, s, t⟩ • q ≠ 0 := by
  have hG : c.gramMatrix μ ≠ 0 := fun h0 ↦
    hμ ((c.cellForm_eq_zero_iff_gramMatrix_eq_zero μ).mpr h0)
  obtain ⟨s, t, hst⟩ : ∃ s t : M μ, c.gramMatrix μ s t ≠ 0 := by
    by_contra h; push Not at h; exact hG (by ext a b; exact h a b)
  have hsym : c.gramMatrix μ t s ≠ 0 := by
    rwa [c.gramMatrix_symm μ t s]
  refine ⟨s, t, Submodule.Quotient.mk (c.cellBasis μ s), ?_⟩
  change Submodule.Quotient.mk (c.basis ⟨μ, s, t⟩ • c.cellBasis μ s) ≠ 0
  rw [c.basis_smul, cellForm_cellBasis]
  intro h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have hz : c.cellForm μ (c.gramMatrix μ t s • c.cellBasis μ s) (c.cellBasis μ t) = 0 :=
    (c.mem_cellRadical μ _).mp h0 (c.cellBasis μ t)
  rw [map_smul, LinearMap.smul_apply, c.cellForm_cellBasis μ s t, smul_eq_mul, mul_eq_zero] at hz
  rcases hz with hts0 | hst0
  · exact hsym hts0
  · exact hst hst0

/-- Pairwise non-isomorphism of active simple radical quotients: if `c.cellForm μ ≠ 0`,
`c.cellForm ν ≠ 0`, and `c.SimpleQuotient μ ≃ₗ[A] c.SimpleQuotient ν`, then `μ = ν`. -/
theorem eq_of_nonempty_linearEquiv_simpleQuotient {μ ν : Λ}
    (hμ : c.cellForm μ ≠ 0) (hν : c.cellForm ν ≠ 0)
    (e : Nonempty (c.SimpleQuotient μ ≃ₗ[A] c.SimpleQuotient ν)) : μ = ν := by
  obtain ⟨f⟩ := e
  have hle1 : μ ≤ ν := by
    by_contra hnot
    obtain ⟨s, t, q, hne⟩ := c.exists_basis_smul_simpleQuotient_ne_zero hν
    have hkill : c.basis ⟨ν, s, t⟩ • f.symm q = 0 :=
      c.smul_simpleQuotient_eq_zero_of_not_le (μ := ν) (ν := μ) hnot
        (c.basis_mem_upperSpan_self ν s t) (f.symm q)
    have hact := congrArg f hkill
    rw [map_smul, f.apply_symm_apply, map_zero] at hact
    exact hne hact
  have hle2 : ν ≤ μ := by
    by_contra hnot
    obtain ⟨s, t, q, hne⟩ := c.exists_basis_smul_simpleQuotient_ne_zero hμ
    have hkill : c.basis ⟨μ, s, t⟩ • f q = 0 :=
      c.smul_simpleQuotient_eq_zero_of_not_le (μ := μ) (ν := ν) hnot
        (c.basis_mem_upperSpan_self μ s t) (f q)
    have hact := congrArg f.symm hkill
    rw [map_smul, f.symm_apply_apply, map_zero] at hact
    exact hne hact
  exact le_antisymm hle1 hle2

/-- Unique classification of simple left `A`-modules by the active cell locus
`{μ : Λ | c.cellForm μ ≠ 0}` over a finite partial order `Λ`. -/
theorem existsUnique_linearEquiv_simpleQuotient [Finite Λ]
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃! μ : Λ, c.cellForm μ ≠ 0 ∧ Nonempty (S ≃ₗ[A] c.SimpleQuotient μ) := by
  obtain ⟨μ, hμ, ⟨e⟩⟩ := c.exists_linearEquiv_simpleQuotient S
  exact ⟨μ, ⟨hμ, ⟨e⟩⟩, fun ν ⟨hν, ⟨e'⟩⟩ ↦
    c.eq_of_nonempty_linearEquiv_simpleQuotient hν hμ ⟨e'.symm.trans e⟩⟩

end Field

end Algebra.WeakCellularBasis
