module

public import PaperLib.LinearAlgebra.Charpoly.Cyclic

/-!
# Primary Kernel Decomposition and Cyclic Nullspace Dimension Formulas

Given an endomorphism $A \in \mathrm{End}_R(M)$ of a module $M$ over a commutative ring $R$,
pairwise coprime polynomials $f_i \in R[X]$ indexed by a finite set $s$ split the kernel of
$\bigl(\prod_{i \in s} f_i\bigr)(A)$ as an internal direct sum
$\bigoplus_{i \in s} \ker(f_i(A))$ without assuming cyclicity or finite dimensionality. In
particular, every element of $\ker\bigl(\bigl(\prod_{i \in s} f_i\bigr)(A)\bigr)$ decomposes
uniquely as a sum of vectors in $\ker(f_i(A))$, yielding an explicit $R$-linear equivalence
`Module.End.kerAevalProdEquivPi`.

Over a field $F$ on a finite-dimensional vector space $V$, when $A \in \mathrm{End}_F(V)$ is a
cyclic endomorphism (equivalently $\mu_{F, A} = \chi_A$), every factorization $d q = \mu_{F, A}$
identifies $\ker(d(A)) = \mathrm{im}(q(A))$ and determines exact dimensions
$\dim_F \ker(d(A)) = \deg(d)$ and $\dim_F \mathrm{im}(q(A)) = \deg(d)$, together with the
complementary-subspace dimension formula for nested divisors $d_1 \mid d_2 \mid \mu_{F, A}$.

## Main declarations

- `Module.End.ker_aeval_mul_eq_sup_of_isCoprime`,
  `Module.End.ker_aeval_prod_eq_biSup_of_pairwise_isCoprime`,
  `Module.End.supIndep_ker_aeval_of_pairwise_isCoprime`,
  `Module.End.iSupIndep_ker_aeval_of_pairwise_isCoprime`: primary kernel decomposition and
  supremum independence for pairwise coprime polynomial families over any commutative ring.
- `Module.End.exists_sum_mem_ker_aeval_of_mem_ker_aeval_prod`,
  `Module.End.eq_of_sum_mem_ker_aeval_eq`, `Module.End.kerAevalProdEquivPi`,
  `Module.End.kerAevalProdEquivPi_symm_apply`, `Module.End.sum_kerAevalProdEquivPi_apply`,
  `Module.End.kerAevalProdEquivPi_eq_iff`: existence, uniqueness, and canonical $R$-linear
  equivalence for coprime kernel decompositions.
- `Module.End.IsCyclicEnd.ker_aeval_eq_range_aeval_of_mul_eq_minpoly`,
  `Module.End.IsCyclicEnd.finrank_ker_aeval_eq_natDegree`,
  `Module.End.finrank_ker_aeval_eq_natDegree_of_minpoly_eq_charpoly`,
  `Module.End.IsCyclicEnd.finrank_range_aeval_eq_natDegree`,
  `Module.End.IsCyclicEnd.finrank_compl_ker_aeval_add`,
  `Module.End.IsCyclicEnd.finrank_compl_ker_aeval`: exact kernel-image duality and nullspace
  dimension formulas for divisors of the minimal polynomial of a cyclic endomorphism over a field.
- `Module.End.finrank_ker_aeval_prodShift_X`,
  `Module.End.finrank_ker_aeval_one_prod_X_sub_one`: non-vacuity and sharpness separation witnesses
  on $F \times F$.

## References

* Omer Cantor, Urban Jezernik, Andoni Zozaya, *Two-generation of traceless matrices over finite
  fields*, arXiv:2404.11240 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Module.End

/-! ### Primary kernel decomposition for pairwise coprime polynomials -/

section PrimaryKernel

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For coprime polynomials $p, q \in R[X]$ over a commutative ring $R$ and any endomorphism
$A \in \mathrm{End}_R(M)$, the kernel of $(pq)(A)$ equals $\ker(p(A)) \sqcup \ker(q(A))$. -/
theorem ker_aeval_mul_eq_sup_of_isCoprime (A : End R M) {p q : R[X]} (hpq : IsCoprime p q) :
    LinearMap.ker (aeval A (p * q)) = LinearMap.ker (aeval A p) ⊔ LinearMap.ker (aeval A q) :=
  (Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hpq).symm

/-- For a finite family of pairwise coprime polynomials $(f_i)_{i \in s}$ over a commutative ring
$R$ and any endomorphism $A \in \mathrm{End}_R(M)$, the kernel of $\bigl(\prod_{i \in s} f_i\bigr)
(A)$ equals the supremum $\bigsqcup_{i \in s} \ker(f_i(A))$. -/
theorem ker_aeval_prod_eq_biSup_of_pairwise_isCoprime (A : End R M) {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    LinearMap.ker (aeval A (∏ i ∈ s, f i)) = ⨆ i ∈ s, LinearMap.ker (aeval A (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [End.one_eq_id]
  | insert a t hat ih =>
    have hcop_at : IsCoprime (f a) (∏ j ∈ t, f j) :=
      IsCoprime.prod_right fun j hj ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hj) (fun h ↦ hat (h ▸ hj))
    have ht : (t : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j) :=
      hcop.mono (by simp)
    rw [Finset.prod_insert hat, A.ker_aeval_mul_eq_sup_of_isCoprime hcop_at, ih ht,
      Finset.iSup_insert]

/-- For a finite family of pairwise coprime polynomials $(f_i)_{i \in s}$ over a commutative ring
$R$ and any endomorphism $A \in \mathrm{End}_R(M)$, the kernels $\{\ker(f_i(A))\}_{i \in s}$ form
a supremum-independent family on $s$. -/
theorem supIndep_ker_aeval_of_pairwise_isCoprime (A : End R M) {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    s.SupIndep fun i ↦ LinearMap.ker (aeval A (f i)) := by
  classical
  rw [Finset.supIndep_iff_disjoint_erase]
  intro i hi
  have hcop_i : IsCoprime (f i) (∏ j ∈ s.erase i, f j) :=
    IsCoprime.prod_right fun j hj ↦
      hcop hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have herase : ((s.erase i : Finset ι) : Set ι).Pairwise fun a b ↦ IsCoprime (f a) (f b) :=
    hcop.mono (by intro x hx; exact Finset.mem_of_mem_erase hx)
  rw [Finset.sup_eq_iSup, ← A.ker_aeval_prod_eq_biSup_of_pairwise_isCoprime (s.erase i) f herase]
  exact Polynomial.disjoint_ker_aeval_of_isCoprime A hcop_i

/-- Subtype form of supremum independence: for a finite family of pairwise coprime polynomials
$(f_i)_{i \in s}$ over a commutative ring $R$, the indexed family
$(\ker(f_i(A)))_{i : s}$ is `iSupIndep`. -/
theorem iSupIndep_ker_aeval_of_pairwise_isCoprime (A : End R M) {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    iSupIndep fun i : s ↦ LinearMap.ker (aeval A (f i)) := by
  classical
  rw [iSupIndep_iff_supIndep_univ, Finset.supIndep_iff_disjoint_erase]
  intro i _
  have hsup := Finset.supIndep_iff_disjoint_erase.mp
    (A.supIndep_ker_aeval_of_pairwise_isCoprime s f hcop) i.val i.property
  have h_eq : (Finset.univ.erase i).sup (fun j : s ↦ LinearMap.ker (aeval A (f j))) =
      (s.erase i.val).sup (fun j ↦ LinearMap.ker (aeval A (f j))) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun j hj ↦ Finset.le_sup (f := fun k ↦ LinearMap.ker (aeval A (f k))) ?_
      exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.property⟩
    · refine Finset.sup_le fun k hk ↦ ?_
      have hks : k ∈ s := Finset.mem_of_mem_erase hk
      have hne : (⟨k, hks⟩ : s) ≠ i := fun h ↦ (Finset.ne_of_mem_erase hk) (congrArg Subtype.val h)
      exact Finset.le_sup (f := fun j : s ↦ LinearMap.ker (aeval A (f j)))
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  rw [h_eq]
  exact hsup

/-- Every element of $\ker\bigl(\bigl(\prod_{i \in s} f_i\bigr)(A)\bigr)$ for pairwise coprime
polynomials $(f_i)_{i \in s}$ is a sum $\sum_{i \in s} u_i$ with $u_i \in \ker(f_i(A))$. -/
theorem exists_sum_mem_ker_aeval_of_mem_ker_aeval_prod (A : End R M) {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j)) {x : M}
    (hx : x ∈ LinearMap.ker (aeval A (∏ i ∈ s, f i))) :
    ∃ u : ι → M, (∀ i ∈ s, u i ∈ LinearMap.ker (aeval A (f i))) ∧ ∑ i ∈ s, u i = x := by
  rw [A.ker_aeval_prod_eq_biSup_of_pairwise_isCoprime s f hcop,
    Submodule.mem_iSup_finset_iff_exists_sum] at hx
  obtain ⟨μ, hμ⟩ := hx
  exact ⟨fun i ↦ (μ i : M), fun i _ ↦ (μ i).property, hμ⟩

/-- Uniqueness of the primary kernel decomposition: for pairwise coprime polynomials
$(f_i)_{i \in s}$, if $u_i, v_i \in \ker(f_i(A))$ satisfy $\sum_{i \in s} u_i = \sum_{i \in s}
v_i$, then $u_i = v_i$ for every $i \in s$. -/
theorem eq_of_sum_mem_ker_aeval_eq (A : End R M) {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j)) {u v : ι → M}
    (hu : ∀ i ∈ s, u i ∈ LinearMap.ker (aeval A (f i)))
    (hv : ∀ i ∈ s, v i ∈ LinearMap.ker (aeval A (f i)))
    (hsum : ∑ i ∈ s, u i = ∑ i ∈ s, v i) :
    ∀ i ∈ s, u i = v i := by
  have hind := (iSupIndep_iff_finsetSum_eq_imp_eq
    (fun i : s ↦ LinearMap.ker (aeval A (f i)))).mp
    (A.iSupIndep_ker_aeval_of_pairwise_isCoprime s f hcop)
  have hsum' : ∑ i : s, u i.val = ∑ i : s, v i.val := by
    rw [Finset.sum_coe_sort s u, Finset.sum_coe_sort s v, hsum]
  intro i hi
  exact hind Finset.univ (fun j : s ↦ u j.val) (fun j : s ↦ v j.val)
    (fun j _ ↦ ⟨hu j.val j.property, hv j.val j.property⟩) hsum' ⟨i, hi⟩ (Finset.mem_univ _)

private noncomputable def kerAevalProdSumMap (A : End R M) {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    (∀ i : s, LinearMap.ker (aeval A (f i))) →ₗ[R]
      LinearMap.ker (aeval A (∏ i ∈ s, f i)) where
  toFun u :=
    ⟨∑ i : s, (u i : M), by
      rw [A.ker_aeval_prod_eq_biSup_of_pairwise_isCoprime s f hcop]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      exact Submodule.mem_iSup_of_mem i.val (Submodule.mem_iSup_of_mem i.property (u i).property)⟩
  map_add' u v := by
    ext
    simp [Finset.sum_add_distrib]
  map_smul' r u := by
    ext
    simp [Finset.smul_sum]

private lemma bijective_kerAevalProdSumMap (A : End R M) {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    Function.Bijective (kerAevalProdSumMap A s f hcop) := by
  classical
  refine ⟨fun u v huv ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hval : ∑ i : s, (u i : M) = ∑ i : s, (v i : M) := congrArg Subtype.val huv
    let u' : ι → M := fun i ↦ if hi : i ∈ s then (u ⟨i, hi⟩ : M) else 0
    let v' : ι → M := fun i ↦ if hi : i ∈ s then (v ⟨i, hi⟩ : M) else 0
    have hsum' : ∑ i ∈ s, u' i = ∑ i ∈ s, v' i := by
      have hu_eq : ∑ i ∈ s, u' i = ∑ i : s, (u i : M) := by
        rw [← Finset.sum_attach s u']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [u', i.property]
      have hv_eq : ∑ i ∈ s, v' i = ∑ i : s, (v i : M) := by
        rw [← Finset.sum_attach s v']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [v', i.property]
      rw [hu_eq, hv_eq, hval]
    have heq := A.eq_of_sum_mem_ker_aeval_eq s f hcop
      (fun i hi ↦ by simp [u', hi]) (fun i hi ↦ by simp [v', hi]) hsum'
    funext i
    apply Subtype.ext
    simpa [u', v', i.property] using heq i.val i.property
  · obtain ⟨u, hu, hsum⟩ := A.exists_sum_mem_ker_aeval_of_mem_ker_aeval_prod s f hcop hx
    refine ⟨fun i : s ↦ ⟨u i.val, hu i.val i.property⟩, Subtype.ext ?_⟩
    change ∑ i : s, u i.val = x
    rw [Finset.sum_coe_sort s u, hsum]

/-- Canonical $R$-linear equivalence between $\ker\bigl(\bigl(\prod_{i \in s} f_i\bigr)(A)\bigr)$
and the finite product $\prod_{i \in s} \ker(f_i(A))$ for pairwise coprime polynomials
$(f_i)_{i \in s}$ over a commutative ring $R$, whose inverse sums the components in $M$. -/
noncomputable def kerAevalProdEquivPi (A : End R M) {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    LinearMap.ker (aeval A (∏ i ∈ s, f i)) ≃ₗ[R] (∀ i : s, LinearMap.ker (aeval A (f i))) :=
  (LinearEquiv.ofBijective (kerAevalProdSumMap A s f hcop)
    (bijective_kerAevalProdSumMap A s f hcop)).symm

/-- Evaluating `(A.kerAevalProdEquivPi s f hcop).symm` on a tuple `u` sums its components inside
$M$. -/
@[simp, grind =]
theorem kerAevalProdEquivPi_symm_apply (A : End R M) {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j))
    (u : ∀ i : s, LinearMap.ker (aeval A (f i))) :
    (((A.kerAevalProdEquivPi s f hcop).symm u : LinearMap.ker (aeval A (∏ i ∈ s, f i))) : M) =
      ∑ i : s, (u i : M) := by
  rfl

/-- Summing the components of `A.kerAevalProdEquivPi s f hcop x` recovers `x` in $M$. -/
theorem sum_kerAevalProdEquivPi_apply (A : End R M) {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j))
    (x : LinearMap.ker (aeval A (∏ i ∈ s, f i))) :
    ∑ i : s, (A.kerAevalProdEquivPi s f hcop x i : M) = (x : M) := by
  have h := A.kerAevalProdEquivPi_symm_apply s f hcop (A.kerAevalProdEquivPi s f hcop x)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- Characterization of the primary decomposition tuple `A.kerAevalProdEquivPi s f hcop x`:
it is the unique tuple `u` whose components sum to `x` in $M$. -/
theorem kerAevalProdEquivPi_eq_iff (A : End R M) {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (f i) (f j))
    (x : LinearMap.ker (aeval A (∏ i ∈ s, f i)))
    (u : ∀ i : s, LinearMap.ker (aeval A (f i))) :
    A.kerAevalProdEquivPi s f hcop x = u ↔ ∑ i : s, (u i : M) = (x : M) := by
  rw [← (A.kerAevalProdEquivPi s f hcop).symm.injective.eq_iff, LinearEquiv.symm_apply_apply,
    Subtype.ext_iff, kerAevalProdEquivPi_symm_apply, eq_comm]

end PrimaryKernel

/-! ### Cyclic endomorphism nullspace dimension formulas over fields -/

section CyclicNullspace

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma aeval_mul_quotient_eq (A : End F V) (hA : A.IsCyclicEnd) (p q : F[X]) :
    aeval A p (hA.quotientSpanMinpolyEquiv (Ideal.Quotient.mk (Ideal.span {minpoly F A}) q)) =
      hA.quotientSpanMinpolyEquiv (Ideal.Quotient.mk (Ideal.span {minpoly F A}) (p * q)) := by
  rw [hA.quotientSpanMinpolyEquiv_mk, hA.quotientSpanMinpolyEquiv_mk, map_mul, mul_apply_eq_comp]

section FiniteDimensional

variable [FiniteDimensional F V]

/-- For a cyclic endomorphism $A \in \mathrm{End}_F(V)$ over a field $F$ and any factorization
$d q = \mu_{F, A}$ of its minimal polynomial, $\ker(d(A)) = \mathrm{im}(q(A))$. -/
theorem IsCyclicEnd.ker_aeval_eq_range_aeval_of_mul_eq_minpoly {A : End F V} (hA : A.IsCyclicEnd)
    {d q : F[X]} (hdq : d * q = minpoly F A) :
    LinearMap.ker (aeval A d) = LinearMap.range (aeval A q) := by
  have hmin_ne : minpoly F A ≠ 0 := (minpoly.monic (LinearMap.isIntegral A)).ne_zero
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, zero_mul] at hdq
    exact hmin_ne hdq.symm
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨y, rfl⟩ := hA.quotientSpanMinpolyEquiv.surjective x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hzero : hA.quotientSpanMinpolyEquiv
        (Ideal.Quotient.mk (Ideal.span {minpoly F A}) (d * r)) = 0 := by
      rw [← aeval_mul_quotient_eq A hA d r]
      exact LinearMap.mem_ker.mp hx
    have hmk : Ideal.Quotient.mk (Ideal.span {minpoly F A}) (d * r) = 0 :=
      (LinearEquiv.map_eq_zero_iff hA.quotientSpanMinpolyEquiv).mp hzero
    have hdvd : minpoly F A ∣ d * r :=
      Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hmk)
    rw [← hdq] at hdvd
    obtain ⟨t, ht⟩ := (mul_dvd_mul_iff_left hd_ne).mp hdvd
    refine ⟨hA.quotientSpanMinpolyEquiv (Ideal.Quotient.mk (Ideal.span {minpoly F A}) t), ?_⟩
    rw [aeval_mul_quotient_eq A hA q t, ← ht]
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul, hdq, minpoly.aeval, LinearMap.zero_apply]

/-- Nullspace dimension formula for a cyclic endomorphism $A \in \mathrm{End}_F(V)$ on a
finite-dimensional $F$-vector space $V$: for every divisor $d \mid \mu_{F, A}$,
$\dim_F \ker(d(A)) = \deg(d)$. -/
theorem IsCyclicEnd.finrank_ker_aeval_eq_natDegree {A : End F V} (hA : A.IsCyclicEnd) {d : F[X]}
    (hd : d ∣ minpoly F A) :
    Module.finrank F (LinearMap.ker (aeval A d)) = d.natDegree := by
  obtain ⟨q, hq⟩ := hd
  have hmin_ne : minpoly F A ≠ 0 := (minpoly.monic (LinearMap.isIntegral A)).ne_zero
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hmin_ne hq
  let φ : F[X] →ₗ[F] LinearMap.ker (aeval A d) :=
    LinearMap.codRestrict (LinearMap.ker (aeval A d))
      ((aeval A q).comp (A.krylovEval hA.cyclicVector))
      (fun r ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, krylovEval_apply, ← mul_apply_eq_comp,
          ← map_mul, ← mul_apply_eq_comp, ← map_mul, ← hq, map_mul, minpoly.aeval,
          zero_mul, LinearMap.zero_apply])
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    rw [hA.ker_aeval_eq_range_aeval_of_mul_eq_minpoly hq.symm] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨r, hr⟩ := hA.surjective_krylovEval_cyclicVector y
    refine ⟨r, Subtype.ext ?_⟩
    change aeval A q (A.krylovEval hA.cyclicVector r) = x
    rw [hr, hy]
  have hker : LinearMap.ker φ = (Ideal.span {d}).restrictScalars F := by
    ext r
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    change aeval A q (A.krylovEval hA.cyclicVector r) = 0 ↔ d ∣ r
    rw [krylovEval_apply, ← mul_apply_eq_comp, ← map_mul, ← krylovEval_apply,
      ← LinearMap.mem_ker, hA.isCyclicVector_cyclicVector.ker_krylovEval,
      Submodule.restrictScalars_mem, Ideal.mem_span_singleton, hq, mul_comm d q]
    exact mul_dvd_mul_iff_left hq_ne
  let e : (F[X] ⧸ Ideal.span {d}) ≃ₗ[F] LinearMap.ker (aeval A d) :=
    (Submodule.Quotient.restrictScalarsEquiv F (Ideal.span {d})).symm.trans <|
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)
  rw [← e.finrank_eq, finrank_quotient_span_eq_natDegree]

/-- Nullspace dimension formula expressed via $\mu_{F, A} = \chi_A$: if the minimal and
characteristic polynomials of $A \in \mathrm{End}_F(V)$ coincide, then every divisor
$d \mid \mu_{F, A}$ satisfies $\dim_F \ker(d(A)) = \deg(d)$. -/
theorem finrank_ker_aeval_eq_natDegree_of_minpoly_eq_charpoly {A : End F V}
    (hm : minpoly F A = A.charpoly) {d : F[X]} (hd : d ∣ minpoly F A) :
    Module.finrank F (LinearMap.ker (aeval A d)) = d.natDegree :=
  (isCyclicEnd_iff_minpoly_eq_charpoly.mpr hm).finrank_ker_aeval_eq_natDegree hd

/-- Image dimension formula for a cyclic endomorphism $A \in \mathrm{End}_F(V)$: for every
factorization $d q = \mu_{F, A}$, $\dim_F \mathrm{im}(q(A)) = \deg(d)$. -/
theorem IsCyclicEnd.finrank_range_aeval_eq_natDegree {A : End F V} (hA : A.IsCyclicEnd)
    {d q : F[X]} (hdq : d * q = minpoly F A) :
    Module.finrank F (LinearMap.range (aeval A q)) = d.natDegree := by
  rw [← hA.ker_aeval_eq_range_aeval_of_mul_eq_minpoly hdq]
  exact hA.finrank_ker_aeval_eq_natDegree ⟨q, hdq.symm⟩

/-- Complementary-subspace dimension sum for nested divisors $d_1 \mid d_2 \mid \mu_{F, A}$ of
the minimal polynomial of a cyclic endomorphism $A \in \mathrm{End}_F(V)$: if $X \le V$ satisfies
$\ker(d_1(A)) \cap X = \{0\}$ and $\ker(d_1(A)) + X = \ker(d_2(A))$, then
$\dim_F X + \deg(d_1) = \deg(d_2)$. -/
theorem IsCyclicEnd.finrank_compl_ker_aeval_add {A : End F V} (hA : A.IsCyclicEnd)
    {d₁ d₂ : F[X]} (hd₁₂ : d₁ ∣ d₂) (hd₂ : d₂ ∣ minpoly F A) {X : Submodule F V}
    (hdisj : Disjoint (LinearMap.ker (aeval A d₁)) X)
    (hsup : LinearMap.ker (aeval A d₁) ⊔ X = LinearMap.ker (aeval A d₂)) :
    Module.finrank F X + d₁.natDegree = d₂.natDegree := by
  have h1 : Module.finrank F (LinearMap.ker (aeval A d₁)) = d₁.natDegree :=
    hA.finrank_ker_aeval_eq_natDegree (dvd_trans hd₁₂ hd₂)
  have h2 : Module.finrank F (LinearMap.ker (aeval A d₂)) = d₂.natDegree :=
    hA.finrank_ker_aeval_eq_natDegree hd₂
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (aeval A d₁)) X
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, h1, h2, add_comm] at hadd
  exact hadd.symm

/-- Complementary-subspace dimension difference for nested divisors $d_1 \mid d_2 \mid \mu_{F, A}$
of the minimal polynomial of a cyclic endomorphism $A \in \mathrm{End}_F(V)$: if $X \le V$
satisfies $\ker(d_1(A)) \cap X = \{0\}$ and $\ker(d_1(A)) + X = \ker(d_2(A))$, then
$\dim_F X = \deg(d_2) - \deg(d_1)$. -/
theorem IsCyclicEnd.finrank_compl_ker_aeval {A : End F V} (hA : A.IsCyclicEnd)
    {d₁ d₂ : F[X]} (hd₁₂ : d₁ ∣ d₂) (hd₂ : d₂ ∣ minpoly F A) {X : Submodule F V}
    (hdisj : Disjoint (LinearMap.ker (aeval A d₁)) X)
    (hsup : LinearMap.ker (aeval A d₁) ⊔ X = LinearMap.ker (aeval A d₂)) :
    Module.finrank F X = d₂.natDegree - d₁.natDegree := by
  have hsum := hA.finrank_compl_ker_aeval_add hd₁₂ hd₂ hdisj hsup
  omega

end FiniteDimensional

end CyclicNullspace

/-! ### Non-vacuity and sharpness separation witnesses on $F \times F$ -/

section Witnesses

variable (F : Type*) [Field F]

/-- Non-vacuity witness on $F \times F$: for the cyclic nilpotent shift `Module.End.prodShift`,
$X \mid \mu_{F, S} = X^2$ and $\dim_F \ker(S) = 1 = \deg(X)$. -/
theorem finrank_ker_aeval_prodShift_X :
    Module.finrank F (LinearMap.ker (aeval (prodShift : End F (F × F)) (X : F[X]))) = 1 := by
  have hdvd : (X : F[X]) ∣ minpoly F (prodShift : End F (F × F)) := by
    rw [minpoly_prodShift]
    exact ⟨X, by rw [sq]⟩
  rw [(isCyclicEnd_prodShift (R := F)).finrank_ker_aeval_eq_natDegree hdvd, natDegree_X]

/-- Sharpness witness on $F \times F$: for the non-cyclic identity operator $1 \in \mathrm{End}_F
(F \times F)$, $X - 1 \mid \mu_{F, 1} = X - 1$ yet $\dim_F \ker((1 - \mathrm{id})) = 2 \neq
1 = \deg(X - 1)$, showing cyclicity cannot be dropped. -/
theorem finrank_ker_aeval_one_prod_X_sub_one :
    (X - 1 : F[X]) ∣ minpoly F (1 : End F (F × F)) ∧
      Module.finrank F (LinearMap.ker (aeval (1 : End F (F × F)) (X - 1 : F[X]))) = 2 ∧
      Module.finrank F (LinearMap.ker (aeval (1 : End F (F × F)) (X - 1 : F[X]))) ≠
        (X - 1 : F[X]).natDegree := by
  have hdvd : (X - 1 : F[X]) ∣ minpoly F (1 : End F (F × F)) := by
    rw [minpoly_one_prod]
  have hker : LinearMap.ker (aeval (1 : End F (F × F)) (X - 1 : F[X])) = ⊤ := by
    rw [map_sub, aeval_X, map_one, sub_self, LinearMap.ker_zero]
  have hdim : Module.finrank F (LinearMap.ker (aeval (1 : End F (F × F)) (X - 1 : F[X]))) = 2 := by
    rw [hker, finrank_top, Module.finrank_prod, Module.finrank_self]
  have hdeg : (X - 1 : F[X]).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : F)
  exact ⟨hdvd, hdim, by rw [hdim, hdeg]; omega⟩

end Witnesses

end Module.End
