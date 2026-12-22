module

public import Mathlib.Algebra.MvPolynomial.Rename
public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Composition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Boundary Macaulay Resultant Formula and Formal Power-Series Quotient Algebras

Develops the boundary Macaulay resultant identity under last-variable zero specialization
(`MvPolynomial.killCompl (Fin.castSucc_injective m)`) and the explicit `PowerSeries R`-free
quotient algebra modulo $z_i^k - t G_i(z)$ over an arbitrary commutative ring `R`:

1. Boundary resultant identity `multivariateResultant_snoc_X_pow`:
   $$\mathrm{Res}_{k,\dots,k}(F_0, \dots, F_{m-1}, x_m^k)
     = \mathrm{Res}_{k,\dots,k}(\overline{F}_0, \dots, \overline{F}_{m-1})^k,$$
   where $\overline{F}_i = \mathrm{killCompl}(\mathrm{Fin.castSucc\_injective}\ m)(F_i)$ sets
   $x_m \mapsto 0$.
2. Explicit `PowerSeries R`-free quotient reduction `formalQuotRed`, `formalQuotRedPS`, and
   multiplication matrix `formalQuotMulMatrix` for the ideal
   $I = (z_0^k - t G_0(z), \dots, z_{m-1}^k - t G_{m-1}(z))$ with $\deg G_i \le k$, proving
   freeness of the quotient via Koszul syzygies for $(z_0^k, \dots, z_{m-1}^k)$ and establishing
   homomorphism, base-change, and constant-term determinant properties.

All proofs use only standard Lean axioms.

## Main declarations

* `MvPolynomial.multivariateResultant_snoc_X_pow`.
* `MvPolynomial.ReducedExp`, `MvPolynomial.reducedMonomial`, `MvPolynomial.formalQuotIdeal`,
  `MvPolynomial.formalQuotRed`, `MvPolynomial.formalQuotRedPS`,
  `MvPolynomial.formalQuotMulMatrix`, `MvPolynomial.formalQuotMulMatrix_mul`,
  `MvPolynomial.constantCoeff_formalQuotMulMatrix_one_sub_X_mul`.

## Formalization notes

None.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

namespace MvPolynomial

public section

open PaperLib.MvPolynomial

/-! ### 1. Boundary Macaulay resultant formula under last-variable zero specialization -/

section LastVariableMaps

private lemma totalDegree_sum_le {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) {d : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma eval_killCompl_castSucc {m : ℕ} {R : Type*} [CommSemiring R]
    (y : Fin m → R) (f : MvPolynomial (Fin (m + 1)) R) :
    eval y (killCompl (Fin.castSucc_injective m) f) = eval (Fin.snoc y 0) f := by
  rw [← aeval_snoc_X_zero_eq_killCompl]
  exact RingHom.congr_fun (MvPolynomial.ringHom_ext
    (f := (eval y).comp (aeval (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0)).toRingHom)
    (g := eval (Fin.snoc y 0))
    (fun _ ↦ by simp)
    (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j)) f

private noncomputable def liftHomogMonomial {m k : ℕ} (α : HomogMonomial m k) :
    HomogMonomial (m + 1) k :=
  ⟨Finsupp.embDomain Fin.castSuccEmb α.val, by
    change (Finsupp.embDomain Fin.castSuccEmb α.val).sum (fun _ n ↦ n) = k
    rw [Finsupp.sum_embDomain]; exact α.property⟩

private lemma liftHomogMonomial_injective {m k : ℕ} :
    Function.Injective (liftHomogMonomial (m := m) (k := k)) := fun _ _ h ↦
  Subtype.ext (Finsupp.embDomain_injective Fin.castSuccEmb (congrArg Subtype.val h))

private lemma irreducible_rename_of_injective {σ τ K : Type*} [Field K]
    {f : σ → τ} (hf : Function.Injective f) {p : MvPolynomial σ K} (hp : Irreducible p) :
    Irreducible (rename f p) := by
  classical
  let e : τ ≃ {t : τ // t ∉ Set.range f} ⊕ σ :=
    { toFun := fun t ↦ if h : t ∈ Set.range f then Sum.inr h.choose else Sum.inl ⟨t, h⟩
      invFun := Sum.elim Subtype.val f
      left_inv := fun t ↦ by
        by_cases h : t ∈ Set.range f
        · simp [h, h.choose_spec]
        · simp [h]
      right_inv := fun x ↦ by
        rcases x with ⟨t, ht⟩ | s
        · simp [ht]
        · have h : f s ∈ Set.range f := ⟨s, rfl⟩
          simp only [Sum.elim_inr, h, ↓reduceDIte]; exact congrArg Sum.inr (hf h.choose_spec) }
  have hcomp : (rename f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) =
      (renameEquiv K e.symm).toAlgHom.comp (rename Sum.inr) :=
    MvPolynomial.algHom_ext fun s ↦ by simp [e]
  rw [hcomp, AlgHom.comp_apply]
  refine (MulEquiv.irreducible_iff (renameEquiv K e.symm).toRingEquiv.toMulEquiv).mpr ?_
  let eqv := (sumAlgEquiv K {t : τ // t ∉ Set.range f} σ).toRingEquiv
  refine (MulEquiv.irreducible_iff eqv.toMulEquiv).mp ?_
  have hmap : ∀ q : MvPolynomial σ K, eqv (rename Sum.inr q) = C q :=
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := eqv.toRingHom.comp (rename Sum.inr).toRingHom)
      (g := (C : MvPolynomial σ K →+* _))
      (fun a ↦ by
        change sumAlgEquiv K _ _ (rename Sum.inr (C a)) = C (C a)
        rw [rename_C, ← algebraMap_eq (R := K), AlgEquiv.commutes]; rfl)
      (fun s ↦ by
        change sumAlgEquiv K _ _ (rename Sum.inr (X s)) = C (X s)
        rw [rename_X, sumAlgEquiv_X_inr]))
  change Irreducible (eqv (rename Sum.inr p)); rw [hmap p]
  refine ⟨fun hu ↦ hp.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have h := congrArg (eval (0 : {t : τ // t ∉ Set.range f} → MvPolynomial σ K))
      (isUnit_iff_exists_inv.mp hu).choose_spec
    rw [map_mul, eval_C, map_one] at h; exact isUnit_iff_exists_inv.mpr ⟨_, h⟩
  · have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ C_ne_zero.mpr hp.ne_zero)
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ C_ne_zero.mpr hp.ne_zero)
    have hdeg := totalDegree_mul_of_isDomain ha_ne hb_ne
    rw [← hab, totalDegree_C] at hdeg
    have ha0 : a = C (a.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hb0 : b = C (b.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    rw [ha0, hb0, ← map_mul] at hab
    exact (hp.isUnit_or_isUnit (C_injective _ _ hab)).imp (fun h ↦ ha0 ▸ h.map C)
      (fun h ↦ hb0 ▸ h.map C)

private lemma exists_unit_mul_pow_of_dvd_pow {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {p f : A} (hp : Irreducible p) (hf_ne : f ≠ 0) :
    ∀ {N : ℕ}, f ∣ p ^ N → ∃ (a : ℕ) (u : Aˣ), f = ↑u * p ^ a := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf_ne
  | unit u hu => intro N _; obtain ⟨u', rfl⟩ := hu; exact ⟨0, u', by simp⟩
  | mul g q hg_ne hq_irred ih =>
    intro N hdvd
    have hq_dvd : q ∣ p :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred).dvd_of_dvd_pow
        ((dvd_mul_right q g).trans hdvd)
    obtain ⟨a, u, hg_eq⟩ := ih hg_ne ((dvd_mul_left g q).trans hdvd)
    obtain ⟨v, hv⟩ := associated_of_dvd_dvd (hq_irred.dvd_symm hp hq_dvd) hq_dvd
    refine ⟨a + 1, u * v, ?_⟩; rw [hg_eq, ← hv, pow_succ]; push_cast; ring

private noncomputable def univSnocXPowForms (m k : ℕ) (R : Type*) [CommSemiring R] :
    Fin m → MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin m × HomogMonomial (m + 1) k) R) :=
  fun i ↦ ∑ β : HomogMonomial (m + 1) k, C (X (i, β)) * monomial β.val 1

private lemma isHomogeneous_univSnocXPowForms (m k : ℕ) (R : Type*) [CommSemiring R] (i : Fin m) :
    (univSnocXPowForms m k R i).IsHomogeneous k :=
  IsHomogeneous.sum _ _ _ fun β _ ↦ (isHomogeneous_monomial (1 : _) β.property).C_mul (X (i, β))

private lemma coeff_univSnocXPowForms (m k : ℕ) (R : Type*) [CommSemiring R]
    (i : Fin m) (α : Fin (m + 1) →₀ ℕ) :
    (univSnocXPowForms m k R i).coeff α =
      if h : Finsupp.degree α = k then X (i, ⟨α, h⟩) else 0 := by
  rw [univSnocXPowForms, coeff_sum]
  simp_rw [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨α, h⟩]
    · simp
    · intro β _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq.symm) hne
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · exact Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ β.property) h

private lemma map_evalSnoc_univSnocXPowForms {m k : ℕ} {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin (m + 1)) R} (hF : ∀ i, (F i).IsHomogeneous k) (i : Fin m) :
    MvPolynomial.map (eval₂Hom (Int.castRingHom R) (fun v ↦ (F v.1).coeff v.2.val))
      (univSnocXPowForms m k ℤ i) = F i := by
  apply MvPolynomial.ext; intro α
  rw [coeff_map, coeff_univSnocXPowForms]; split_ifs with h
  · simp
  · rw [map_zero]; by_contra hne
    rw [Finsupp.degree_apply] at h
    exact h (by simpa [Finsupp.weight_apply, Finsupp.sum] using hF i (Ne.symm hne))

private lemma killCompl_univSnocXPowForms (m k : ℕ) (R : Type*) [CommSemiring R]
    (i : Fin m) :
    killCompl (Fin.castSucc_injective m) (univSnocXPowForms m k R i) =
      MvPolynomial.map (rename fun v : ResultantVar m (fun _ ↦ k) ↦
        (v.1, liftHomogMonomial v.2)).toRingHom (univHomogPoly m (fun _ ↦ k) R i) := by
  apply MvPolynomial.ext; intro α
  rw [coeff_killCompl, coeff_univSnocXPowForms, coeff_map, coeff_univHomogPoly]
  have hmap : Finsupp.mapDomain Fin.castSucc α = Finsupp.embDomain Fin.castSuccEmb α :=
    (Finsupp.embDomain_eq_mapDomain Fin.castSuccEmb α).symm
  have hdeg_eq : Finsupp.degree (Finsupp.mapDomain Fin.castSucc α) = Finsupp.degree α := by
    rw [hmap]; change (Finsupp.embDomain Fin.castSuccEmb α).sum (fun _ n ↦ n) = _
    rw [Finsupp.sum_embDomain]; rfl
  split_ifs with h1 h2 h3
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    congr 1; exact Prod.ext rfl (Subtype.ext hmap)
  · exact absurd (hdeg_eq ▸ h1) h2
  · exact absurd (hdeg_eq.symm ▸ h3) h1
  · simp

private lemma eval_univSnocXPow_spec {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {S : Type*} [CommRing S]
    (F' : Fin m → MvPolynomial (Fin (m + 1)) S) (hF' : ∀ i, (F' i).IsHomogeneous k) :
    let liftVar : ResultantVar m (fun _ ↦ k) → Fin m × HomogMonomial (m + 1) k :=
      fun v ↦ (v.1, liftHomogMonomial v.2)
    let ev : MvPolynomial (Fin m × HomogMonomial (m + 1) k) ℤ →+* S :=
      eval₂Hom (Int.castRingHom S) (fun v ↦ (F' v.1).coeff v.2.val)
    ev (multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)
        (Fin.snoc (univSnocXPowForms m k ℤ) ((X (Fin.last m)) ^ k))) =
      multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)
        (Fin.snoc F' ((X (Fin.last m)) ^ k)) ∧
    ev (rename liftVar (univResultant hm (d := fun _ ↦ k) (fun _ ↦ hk))) =
      multivariateResultant hm (d := fun _ ↦ k) (fun _ ↦ hk)
        (fun i ↦ killCompl (Fin.castSucc_injective m) (F' i)) := by
  intro liftVar ev
  have hF'eq := map_evalSnoc_univSnocXPowForms hF'
  refine ⟨by rw [map_multivariateResultant]; congr 1; funext j
             exact Fin.lastCases (by simp) (fun i ↦ by simpa using hF'eq i) j, ?_⟩
  have hP_eq : rename liftVar (univResultant hm (d := fun _ ↦ k) (fun _ ↦ hk)) =
      multivariateResultant hm (d := fun _ ↦ k) (fun _ ↦ hk)
        (fun i ↦ killCompl (Fin.castSucc_injective m) (univSnocXPowForms m k ℤ i)) := by
    rw [show (fun i ↦ killCompl (Fin.castSucc_injective m) (univSnocXPowForms m k ℤ i)) =
        fun i ↦ MvPolynomial.map (rename liftVar).toRingHom (univHomogPoly m (fun _ ↦ k) ℤ i) from
      _root_.funext (killCompl_univSnocXPowForms m k ℤ), ← map_multivariateResultant]
    change (rename liftVar).toRingHom _ = (rename liftVar).toRingHom _
    congr 1; rw [multivariateResultant_def]
    refine (RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (evalResultantCoeffs (d := fun _ ↦ k)
          (univHomogPoly m (fun _ ↦ k) ℤ)).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom (MvPolynomial (ResultantVar m fun _ ↦ k) ℤ))))
      (g := RingHom.id _)
      (fun _ ↦ by simp) fun v ↦ by
        simp only [RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          evalResultantCoeffs_X, coeff_univHomogPoly, RingHom.id_apply]
        split_ifs with h <;> [rfl; exact absurd v.2.property h]) _).symm
  rw [hP_eq, map_multivariateResultant]; congr 1; funext i
  rw [← killCompl_map (Fin.castSucc_injective m), hF'eq i]

/-- **Boundary specialization formula**: adjoining $x_m^k$ to $m$ homogeneous forms of degree $k$
in $m + 1$ variables yields the $k$-th power of the resultant of their restrictions to
$x_m = 0$ via `MvPolynomial.killCompl (Fin.castSucc_injective m)`. -/
theorem multivariateResultant_snoc_X_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin (m + 1)) R}
    (hF : ∀ i, (F i).IsHomogeneous k) :
    multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)
        (Fin.snoc F ((X (Fin.last m) : MvPolynomial (Fin (m + 1)) R) ^ k)) =
      (multivariateResultant hm (d := fun _ ↦ k) (fun _ ↦ hk)
        (fun i ↦ killCompl (Fin.castSucc_injective m) (F i))) ^ k := by
  let V := Fin m × HomogMonomial (m + 1) k
  let liftVar : ResultantVar m (fun _ ↦ k) → V := fun v ↦ (v.1, liftHomogMonomial v.2)
  have hlift_inj : Function.Injective liftVar := fun _ _ h ↦
    Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (liftHomogMonomial_injective (Prod.mk.inj h).2))
  let Φ_Z : MvPolynomial V ℤ := multivariateResultant (n := m + 1) (by omega)
    (d := fun _ ↦ k) (fun _ ↦ hk) (Fin.snoc (univSnocXPowForms m k ℤ) ((X (Fin.last m)) ^ k))
  let P_Z : MvPolynomial V ℤ := rename liftVar (univResultant hm (d := fun _ ↦ k) (fun _ ↦ hk))
  suffices huniv : Φ_Z = P_Z ^ k by
    obtain ⟨h1, h2⟩ := eval_univSnocXPow_spec hm hk F hF
    have h := congrArg (eval₂Hom (Int.castRingHom R) (fun v ↦ (F v.1).coeff v.2.val)) huniv
    rwa [map_pow, h1, h2] at h
  let K := AlgebraicClosure ℚ
  apply MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
  let Φ_K := MvPolynomial.map (Int.castRingHom K) Φ_Z
  let P_K := MvPolynomial.map (Int.castRingHom K) P_Z
  rw [map_pow]; change Φ_K = P_K ^ k
  have hev_K : ∀ {S : Type} [CommRing S] [Algebra K S]
      (F' : Fin m → MvPolynomial (Fin (m + 1)) S), (∀ i, (F' i).IsHomogeneous k) →
      let ev : MvPolynomial V K →ₐ[K] S := aeval (fun v ↦ (F' v.1).coeff v.2.val)
      ev Φ_K = multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)
        (Fin.snoc F' ((X (Fin.last m)) ^ k)) ∧
      ev P_K = multivariateResultant hm (d := fun _ ↦ k) (fun _ ↦ hk)
        (fun i ↦ killCompl (Fin.castSucc_injective m) (F' i)) := by
    intro S _ _ F' hF' ev
    have hcomp : ev.toRingHom.comp (MvPolynomial.map (Int.castRingHom K)) =
        eval₂Hom (Int.castRingHom S) (fun v ↦ (F' v.1).coeff v.2.val) :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [ev]) (fun _ ↦ by simp [ev])
    obtain ⟨h1, h2⟩ := eval_univSnocXPow_spec hm hk F' hF'
    exact ⟨(RingHom.congr_fun hcomp _).trans h1, (RingHom.congr_fun hcomp _).trans h2⟩
  have hP_irred : Irreducible P_K := by
    dsimp only [P_K, P_Z]; rw [map_rename]
    exact irreducible_rename_of_injective hlift_inj
      (irreducible_map_univResultant hm (fun _ ↦ hk) K)
  have hΦ_ne : Φ_K ≠ 0 := fun h0 ↦ by
    obtain ⟨h1, _⟩ := hev_K (S := K) (fun i ↦ (X i.castSucc : MvPolynomial (Fin (m + 1)) K) ^ k)
      (fun i ↦ isHomogeneous_X_pow i.castSucc k)
    change aeval _ Φ_K = _ at h1
    rw [h0, map_zero, show Fin.snoc (fun i : Fin m ↦ (X i.castSucc : MvPolynomial _ K) ^ k)
      ((X (Fin.last m)) ^ k) = fun j : Fin (m + 1) ↦ X j ^ k from
        _root_.funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j,
      multivariateResultant_X_pow] at h1
    exact zero_ne_one h1
  have hP_rad : P_K ∈ (Ideal.span {Φ_K}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]; intro u hu
    have hu0 : aeval u Φ_K = 0 :=
      (mem_zeroLocus_iff.mp hu) Φ_K (Ideal.subset_span (Set.mem_singleton _))
    let F'_u : Fin m → MvPolynomial (Fin (m + 1)) K :=
      fun i ↦ MvPolynomial.map (eval u) (univSnocXPowForms m k K i)
    have hF'_hom : ∀ i, (F'_u i).IsHomogeneous k :=
      fun i ↦ (isHomogeneous_univSnocXPowForms m k K i).map _
    have hcoeff_u : (fun v : V ↦ (F'_u v.1).coeff v.2.val) = u := by
      funext ⟨i, β⟩; rw [coeff_map, coeff_univSnocXPowForms]
      split_ifs with h <;> [simp; exact absurd β.property h]
    obtain ⟨hΦu, hPu⟩ := hev_K (S := K) F'_u hF'_hom
    change aeval _ Φ_K = _ at hΦu; change aeval _ P_K = _ at hPu
    rw [hcoeff_u] at hΦu hPu; rw [hΦu] at hu0
    have hsnoc_hom : ∀ j : Fin (m + 1),
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (m + 1)) K) F'_u
          ((X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^ k) j).IsHomogeneous k :=
      fun j ↦ Fin.lastCases (by simpa using isHomogeneous_X_pow (Fin.last m) k)
        (fun i ↦ by simpa using hF'_hom i) j
    obtain ⟨x, hx_ne, hx_root⟩ := (multivariateResultant_eq_zero_iff (n := m + 1) (by omega)
      (fun _ ↦ hk) hsnoc_hom).mp hu0
    have hx_last : x (Fin.last m) = 0 :=
      eq_zero_of_pow_eq_zero (by simpa using hx_root (Fin.last m))
    let y : Fin m → K := fun i ↦ x i.castSucc
    have hx_eq : x = Fin.snoc y 0 :=
      _root_.funext fun j ↦ Fin.lastCases (by simp [hx_last]) (fun i ↦ by simp [y]) j
    rw [hPu]
    refine (multivariateResultant_eq_zero_iff hm (fun _ ↦ hk)
      (fun i ↦ (hF'_hom i).killCompl (Fin.castSucc_injective m))).mpr ⟨y, fun hy0 ↦ hx_ne
        (_root_.funext fun j ↦ Fin.lastCases hx_last (fun i ↦ congrFun hy0 i) j), fun i ↦ ?_⟩
    rw [eval_killCompl_castSucc, ← hx_eq]; simpa using hx_root i.castSucc
  obtain ⟨N, hN_dvd⟩ := hP_rad; rw [Ideal.mem_span_singleton] at hN_dvd
  obtain ⟨a, u_unit, hΦ_fac⟩ := exists_unit_mul_pow_of_dvd_pow hP_irred hΦ_ne hN_dvd
  have hc_eq : (u_unit : MvPolynomial V K) = C ((u_unit : MvPolynomial V K).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (by
      have h1 := totalDegree_mul_of_isDomain u_unit.ne_zero u_unit⁻¹.ne_zero
      rw [Units.mul_inv, totalDegree_one] at h1; omega)
  set c : K := (u_unit : MvPolynomial V K).coeff 0; rw [hc_eq] at hΦ_fac
  have hc_one : c = 1 := by
    let F1 : Fin m → MvPolynomial (Fin (m + 1)) K := fun i ↦ X i.castSucc ^ k
    obtain ⟨hΦ1, hP1⟩ := hev_K (S := K) F1 (fun i ↦ isHomogeneous_X_pow i.castSucc k)
    change aeval _ Φ_K = _ at hΦ1; change aeval _ P_K = _ at hP1
    have h1 := congrArg (aeval (fun v : V ↦ (F1 v.1).coeff v.2.val)) hΦ_fac
    simp only [map_mul, map_pow, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [hΦ1, hP1, show Fin.snoc F1 ((X (Fin.last m)) ^ k) = fun j : Fin (m + 1) ↦ X j ^ k from
        _root_.funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp [F1]) j,
      show (fun i ↦ killCompl (Fin.castSucc_injective m) (F1 i)) = fun i : Fin m ↦ X i ^ k from
        _root_.funext fun i ↦ by simp [F1, map_pow, killCompl_X],
      multivariateResultant_X_pow, multivariateResultant_X_pow, one_pow, mul_one] at h1
    exact h1.symm
  have ha_eq : a = k := by
    let FT : Fin m → MvPolynomial (Fin (m + 1)) (Polynomial K) :=
      fun i ↦ C Polynomial.X * X i.castSucc ^ k
    obtain ⟨hΦT, hPT⟩ := hev_K (S := Polynomial K) FT
      (fun i ↦ (isHomogeneous_X_pow i.castSucc k).C_mul _)
    change aeval _ Φ_K = _ at hΦT; change aeval _ P_K = _ at hPT
    have h1 := congrArg (aeval (R := K) (S₁ := Polynomial K)
      (fun v : V ↦ (FT v.1).coeff v.2.val)) hΦ_fac
    simp only [map_pow, hc_one, map_one, one_mul] at h1
    rw [hΦT, hPT, show Fin.snoc FT ((X (Fin.last m)) ^ k) =
        fun j : Fin (m + 1) ↦ C (Fin.lastCases (1 : Polynomial K) (fun _ ↦ Polynomial.X) j) *
          X j ^ k from _root_.funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp [FT]) j,
      show (fun i ↦ killCompl (Fin.castSucc_injective m) (FT i)) =
          fun i : Fin m ↦ C Polynomial.X * X i ^ k from
        _root_.funext fun i ↦ by simp [FT, map_mul, map_pow, killCompl_X],
      multivariateResultant_diagonal, multivariateResultant_diagonal_const] at h1
    have hprod_lhs :
        (∏ j : Fin (m + 1), (Fin.lastCases (1 : Polynomial K) (fun _ ↦ Polynomial.X) j) ^
          (∏ r ∈ Finset.univ.erase j, k)) = Polynomial.X ^ (m * k ^ m) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.lastCases_last, one_pow, mul_one, Fin.lastCases_castSucc,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul, mul_comm (k ^ m)]
    have hprod_rhs :
        ((∏ _i : Fin m, (Polynomial.X : Polynomial K) ^ (k ^ (m - 1))) ^ a) =
          Polynomial.X ^ (m * k ^ (m - 1) * a) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [hprod_lhs, hprod_rhs] at h1
    have hdeg := congrArg Polynomial.natDegree h1; simp only [Polynomial.natDegree_X_pow] at hdeg
    have hk_split : k ^ m = k ^ (m - 1) * k := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hpos : 0 < m * k ^ (m - 1) :=
      Nat.mul_pos (by omega) (pow_pos (by omega) _)
    exact (Nat.eq_of_mul_eq_mul_left hpos (by rw [← hdeg, hk_split]; ring)).symm
  rw [hΦ_fac, hc_one, ha_eq, map_one, one_mul]

end LastVariableMaps

/-! ### 2. Explicit formal power-series quotient algebra for $z_i^k - t G_i(z)$ -/

section FormalQuotient

/-- Reduced multi-exponents in $\{0, \dots, k - 1\}^m$. -/
abbrev ReducedExp (m k : ℕ) : Type := Fin m → Fin k

/-- Monomial $\prod_{i=0}^{m-1} z_i^{e_i}$ associated to a reduced multi-exponent `e`. -/
noncomputable def reducedMonomial {m k : ℕ} {R : Type*} [CommSemiring R]
    (e : ReducedExp m k) : MvPolynomial (Fin m) R :=
  monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (e i).val) 1

theorem reducedMonomial_def {m k : ℕ} {R : Type*} [CommSemiring R] (e : ReducedExp m k) :
    (reducedMonomial e : MvPolynomial (Fin m) R) =
      monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (e i).val) 1 := by
  unfold reducedMonomial; rfl

theorem reducedMonomial_eq_prod {m k : ℕ} {R : Type*} [CommSemiring R] (e : ReducedExp m k) :
    (reducedMonomial e : MvPolynomial (Fin m) R) = ∏ i : Fin m, X i ^ (e i).val := by
  rw [reducedMonomial_def, monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl

@[simp]
theorem map_reducedMonomial {m k : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (e : ReducedExp m k) :
    MvPolynomial.map φ (reducedMonomial e : MvPolynomial (Fin m) R) = reducedMonomial e := by
  simp [reducedMonomial_def]

@[simp]
theorem eval_reducedMonomial {m k : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin m → R) (e : ReducedExp m k) :
    eval x (reducedMonomial e : MvPolynomial (Fin m) R) = ∏ i : Fin m, x i ^ (e i).val := by
  rw [reducedMonomial_eq_prod, map_prod]; simp

/-- Ideal of `MvPolynomial (Fin m) (PowerSeries R)` generated by $z_i^k - t G_i(z)$. -/
noncomputable def formalQuotIdeal {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) : Ideal (MvPolynomial (Fin m) (PowerSeries R)) :=
  Ideal.span (Set.range fun i : Fin m ↦
    (X i : MvPolynomial (Fin m) (PowerSeries R)) ^ k -
      C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i))

theorem formalQuotIdeal_def {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) :
    formalQuotIdeal k G = Ideal.span (Set.range fun i : Fin m ↦
      (X i : MvPolynomial (Fin m) (PowerSeries R)) ^ k -
        C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i)) := by
  unfold formalQuotIdeal; rfl

private noncomputable def liftMonomialLinear {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (f : (σ →₀ ℕ) → M) : MvPolynomial σ R →ₗ[R] M where
  toFun p := ∑ α ∈ p.support, p.coeff α • f α
  map_add' p q := by
    classical
    have sub : ∀ (u : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)}, u.support ⊆ s →
        ∑ α ∈ u.support, u.coeff α • f α = ∑ α ∈ s, u.coeff α • f α := fun u {s} hs ↦
      Finset.sum_subset hs fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_smul]
    rw [sub (p + q) support_add, sub p Finset.subset_union_left, sub q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, add_apply, add_smul]
  map_smul' r p := by
    classical
    have hsub : (r • p).support ⊆ p.support := fun α hα ↦
      mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hα) <| by
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, h0, smul_zero]
    rw [Finset.sum_subset hsub fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_smul],
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_smul]

private lemma liftMonomialLinear_monomial {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (f : (σ →₀ ℕ) → M) (α : σ →₀ ℕ) (c : R) :
    liftMonomialLinear f (monomial α c) = c • f α := by
  classical
  change ∑ β ∈ (monomial α c).support, (monomial α c).coeff β • f β = c • f α
  by_cases hc : c = 0
  · simp [hc]
  · rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), Finset.sum_singleton,
      coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private noncomputable def redRemStep {m : ℕ} (k : ℕ) {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin m) R →ₗ[R] (ReducedExp m k → R) :=
  LinearMap.pi fun e : ReducedExp m k ↦
    lcoeff R (Finsupp.equivFunOnFinite.symm fun i ↦ (e i).val)

private noncomputable def redQuoStep {m : ℕ} (k : ℕ) {R : Type*} [CommSemiring R] (i : Fin m) :
    MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  liftMonomialLinear fun α : Fin m →₀ ℕ ↦
    if h : ∃ j : Fin m, k ≤ α j then
      if Fin.find (fun j : Fin m ↦ k ≤ α j) h = i then
        monomial (α - Finsupp.single i k) (1 : R)
      else 0
    else 0

private noncomputable def redStepOp {m : ℕ} (k : ℕ) {R : Type*} [CommSemiring R]
    (G : Fin m → MvPolynomial (Fin m) R) :
    MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  ∑ i : Fin m, (LinearMap.mulRight R (G i)).comp (redQuoStep k i)

private lemma redDecomp_eq {m : ℕ} (k : ℕ) {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin m) R) :
    p = (∑ e : ReducedExp m k, C (redRemStep k p e) * reducedMonomial e) +
      ∑ i : Fin m, redQuoStep k i p * X i ^ k := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    by_cases h : ∃ j : Fin m, k ≤ α j
    · let i₀ : Fin m := Fin.find (fun j : Fin m ↦ k ≤ α j) h
      have hi₀ : k ≤ α i₀ := Fin.find_spec h
      have hrem : ∀ e : ReducedExp m k, redRemStep k (monomial α c) e = 0 := fun e ↦ by
        rw [redRemStep, LinearMap.pi_apply, lcoeff_apply, coeff_monomial]
        split_ifs with heq
        · exfalso
          have h1 : α i₀ = (e i₀).val := (congrArg (fun g : Fin m →₀ ℕ ↦ g i₀) heq).symm
          have h2 := (e i₀).isLt; omega
        · rfl
      rw [Finset.sum_eq_zero (fun e _ ↦ by simp [hrem e]), zero_add, Finset.sum_eq_single i₀]
      · simp only [redQuoStep, liftMonomialLinear_monomial]
        split_ifs with h1
        · rw [smul_monomial, smul_eq_mul, mul_one, X_pow_eq_monomial, monomial_mul_monomial,
            mul_one, show α - Finsupp.single i₀ k + Finsupp.single i₀ k = α by
              ext j; by_cases hj : j = i₀
              · subst hj; simp [hi₀]
              · simp [hj]]
        · exact absurd rfl h1
      · intro i _ hi; simp only [redQuoStep, liftMonomialLinear_monomial]
        split_ifs with h1 <;> [exact absurd h1.symm hi; rw [smul_zero, zero_mul]]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · push Not at h; let e₀ : ReducedExp m k := fun i ↦ ⟨α i, h i⟩
      have hnot : ¬ ∃ j : Fin m, k ≤ α j := by push Not; exact h
      have hsum_quo : (∑ i : Fin m, redQuoStep k i (monomial α c) * X i ^ k) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp [redQuoStep, liftMonomialLinear_monomial, hnot]
      rw [hsum_quo, add_zero, Finset.sum_eq_single e₀]
      · have hα_eq : (Finsupp.equivFunOnFinite.symm fun i ↦ (e₀ i).val) = α := by ext i; rfl
        rw [redRemStep, LinearMap.pi_apply, lcoeff_apply, hα_eq, coeff_monomial,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), reducedMonomial_def, hα_eq,
          C_mul_monomial, mul_one]
      · intro e _ hne; rw [redRemStep, LinearMap.pi_apply, lcoeff_apply, coeff_monomial]
        split_ifs with heq
        · exfalso; apply hne; funext i; apply Fin.ext
          exact congrArg (fun g : Fin m →₀ ℕ ↦ g i) heq
        · simp
      · intro habs; exact absurd (Finset.mem_univ _) habs
  | add p q hp hq =>
    calc p + q = ((∑ e : ReducedExp m k, C (redRemStep k p e) * reducedMonomial e) +
            ∑ i : Fin m, redQuoStep k i p * X i ^ k) +
          ((∑ e : ReducedExp m k, C (redRemStep k q e) * reducedMonomial e) +
            ∑ i : Fin m, redQuoStep k i q * X i ^ k) := by rw [← hp, ← hq]
      _ = _ := by simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, add_mul]; ac_rfl

private lemma redQuoStep_totalDegree_bound {m : ℕ} (k : ℕ) {R : Type*} [CommSemiring R]
    (i : Fin m) (p : MvPolynomial (Fin m) R) :
    ∀ β ∈ (redQuoStep k i p).support, β.sum (fun _ n ↦ n) + k ≤ p.totalDegree := by
  intro β hβ
  obtain ⟨α, hα_sup, hβ_in⟩ := Finset.mem_biUnion.mp (support_sum hβ)
  dsimp only at hβ_in; split_ifs at hβ_in with h hi
  · rw [smul_monomial, smul_eq_mul, mul_one] at hβ_in
    have hβα : β = α - Finsupp.single i k := Finset.mem_singleton.mp (support_monomial_subset hβ_in)
    have hi_le : k ≤ α i := hi ▸ Fin.find_spec h
    have hsum : β.sum (fun _ n ↦ n) + k = α.sum (fun _ n ↦ n) := by
      have herase : ∑ j ∈ Finset.univ.erase i, (α - Finsupp.single i k) j =
          ∑ j ∈ Finset.univ.erase i, α j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hβα, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), herase]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    exact hsum.le.trans (le_totalDegree hα_sup)
  · simp at hβ_in
  · simp at hβ_in

private lemma totalDegree_redStepOp_iterate_le {m : ℕ} (k : ℕ) {R : Type*} [CommSemiring R]
    {G : Fin m → MvPolynomial (Fin m) R} (hG : ∀ i, (G i).totalDegree ≤ k)
    (s : ℕ) (p : MvPolynomial (Fin m) R) :
    ((redStepOp k G)^[s] p).totalDegree ≤ p.totalDegree := by
  have h1 : ∀ q : MvPolynomial (Fin m) R, (redStepOp k G q).totalDegree ≤ q.totalDegree :=
    fun q ↦ by
      rw [redStepOp, LinearMap.sum_apply]; refine totalDegree_sum_le _ _ fun i _ ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
      by_cases h0 : redQuoStep k i q = 0
      · simp [h0]
      · refine (totalDegree_mul _ _).trans ?_
        obtain ⟨β, hβ, hmax⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h0)
          (fun s ↦ s.sum fun _ n ↦ n)
        have := redQuoStep_totalDegree_bound k i q β hβ; have := hG i; rw [totalDegree, hmax]; omega
  induction s generalizing p with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (h1 p)

private lemma map_redQuoStep {m : ℕ} (k : ℕ) {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i : Fin m) (p : MvPolynomial (Fin m) R) :
    MvPolynomial.map φ (redQuoStep k i p) = redQuoStep k i (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [map_monomial]; simp only [redQuoStep, liftMonomialLinear_monomial]
    split_ifs <;> simp [smul_monomial]
  | add p q hp hq => simp [map_add, hp, hq]

private lemma map_redStepOp_iterate {m : ℕ} (k : ℕ) {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (G : Fin m → MvPolynomial (Fin m) R) (s : ℕ)
    (p : MvPolynomial (Fin m) R) :
    MvPolynomial.map φ ((redStepOp k G)^[s] p) =
      (redStepOp k (fun i ↦ MvPolynomial.map φ (G i)))^[s] (MvPolynomial.map φ p) := by
  induction s generalizing p with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1; simp [redStepOp, map_sum, map_mul, map_redQuoStep]

/-- Reduction map `MvPolynomial (Fin m) R →ₗ[R] (ReducedExp m k → PowerSeries R)` sending
`p` to the power-series vector of coefficients of `p` in the reduced-monomial basis modulo
`formalQuotIdeal k G`. -/
noncomputable def formalQuotRed {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) :
    MvPolynomial (Fin m) R →ₗ[R] (ReducedExp m k → PowerSeries R) where
  toFun p e := PowerSeries.mk fun s ↦ redRemStep k ((redStepOp k G)^[s] p) e
  map_add' p q := by
    funext e; ext s
    have hiter : ∀ n, (redStepOp k G)^[n] (p + q) =
        (redStepOp k G)^[n] p + (redStepOp k G)^[n] q := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', ih]
    rw [Pi.add_apply, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      hiter s, map_add, Pi.add_apply]
  map_smul' r p := by
    funext e; ext s
    have hiter : ∀ n, (redStepOp k G)^[n] (r • p) = r • (redStepOp k G)^[n] p := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', ih]
    rw [RingHom.id_apply, Pi.smul_apply, map_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      hiter s, map_smul, Pi.smul_apply]

private lemma formalQuotRed_coeff {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (p : MvPolynomial (Fin m) R)
    (e : ReducedExp m k) (s : ℕ) :
    PowerSeries.coeff s (formalQuotRed k G p e) =
      ((redStepOp k G)^[s] p).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (e i).val) := by
  unfold formalQuotRed
  exact PowerSeries.coeff_mk s (fun n ↦ redRemStep k ((redStepOp k G)^[n] p) e)

theorem map_formalQuotRed {m : ℕ} (k : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (G : Fin m → MvPolynomial (Fin m) R) (p : MvPolynomial (Fin m) R)
    (e : ReducedExp m k) :
    PowerSeries.map φ (formalQuotRed k G p e) =
      formalQuotRed k (fun i ↦ MvPolynomial.map φ (G i)) (MvPolynomial.map φ p) e := by
  ext s
  rw [PowerSeries.coeff_map, formalQuotRed_coeff, formalQuotRed_coeff,
    ← coeff_map (f := φ) ((redStepOp k G)^[s] p), map_redStepOp_iterate]

/-- `PowerSeries R`-linear extension of `formalQuotRed` to
`MvPolynomial (Fin m) (PowerSeries R)`. -/
noncomputable def formalQuotRedPS {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) :
    MvPolynomial (Fin m) (PowerSeries R) →ₗ[PowerSeries R] (ReducedExp m k → PowerSeries R) :=
  liftMonomialLinear fun α : Fin m →₀ ℕ ↦ formalQuotRed k G (monomial α 1)

theorem formalQuotRedPS_monomial {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (α : Fin m →₀ ℕ) (c : PowerSeries R) :
    formalQuotRedPS k G (monomial α c) = c • formalQuotRed k G (monomial α 1) :=
  liftMonomialLinear_monomial _ α c

theorem formalQuotRedPS_map_C {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (p : MvPolynomial (Fin m) R) :
    formalQuotRedPS k G (MvPolynomial.map PowerSeries.C p) = formalQuotRed k G p := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [map_monomial, formalQuotRedPS_monomial,
      show monomial α c = c • (monomial α 1 : MvPolynomial (Fin m) R) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    funext e; ext s; simp [PowerSeries.coeff_C_mul]
  | add p q hp hq => simp [map_add, hp, hq]

theorem map_formalQuotRedPS {m : ℕ} (k : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (G : Fin m → MvPolynomial (Fin m) R)
    (p : MvPolynomial (Fin m) (PowerSeries R)) (e : ReducedExp m k) :
    PowerSeries.map φ (formalQuotRedPS k G p e) =
      formalQuotRedPS k (fun i ↦ MvPolynomial.map φ (G i))
        (MvPolynomial.map (PowerSeries.map φ) p) e := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [map_monomial, formalQuotRedPS_monomial, formalQuotRedPS_monomial]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    congr 1; simpa [map_monomial] using map_formalQuotRed k φ G (monomial α 1) e
  | add p q hp hq => simp [map_add, hp, hq]

/-- `formalQuotRedPS` sends each reduced monomial `reducedMonomial e` to `Pi.single e 1`. -/
@[simp]
theorem formalQuotRedPS_reducedMonomial {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (e : ReducedExp m k) :
    formalQuotRedPS k G (reducedMonomial e) = Pi.single e 1 := by
  rw [← map_reducedMonomial PowerSeries.C e, formalQuotRedPS_map_C]
  have hstep : redStepOp k G (reducedMonomial e) = 0 := by
    rw [redStepOp, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, reducedMonomial_def, redQuoStep,
      liftMonomialLinear_monomial]
    have hnot : ¬ ∃ j : Fin m, k ≤ (Finsupp.equivFunOnFinite.symm fun r ↦ (e r).val) j := by
      rintro ⟨j, hj⟩; exact absurd (e j).isLt (not_lt.mpr (by simpa using hj))
    simp only [hnot, ↓reduceDIte, smul_zero, zero_mul]
  funext e'; ext s; rw [formalQuotRed_coeff]
  cases s with
  | zero =>
    simp only [Function.iterate_zero, id_eq, reducedMonomial_def, coeff_monomial]
    by_cases he : e' = e
    · subst he; simp
    · split_ifs with heq
      · exfalso; apply he; funext j; apply Fin.ext
        exact congrArg (fun g : Fin m →₀ ℕ ↦ g j) heq
      · simp [Pi.single_eq_of_ne he]
  | succ s =>
    rw [Function.iterate_succ_apply, hstep]
    have h0 : ∀ n, (redStepOp k G)^[n] (0 : MvPolynomial (Fin m) R) = 0 := fun n ↦ by
      induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
    rw [h0]; by_cases he : e' = e
    · subst he; simp [PowerSeries.coeff_one]
    · simp [Pi.single_eq_of_ne he]

private noncomputable def psPolyCoeff {m : ℕ} {R : Type*} [CommRing R] (s : ℕ) :
    MvPolynomial (Fin m) (PowerSeries R) →+ MvPolynomial (Fin m) R where
  toFun f := ∑ α ∈ f.support, monomial α (PowerSeries.coeff s (f.coeff α))
  map_zero' := by simp
  map_add' f g := by
    classical
    have sub : ∀ (u : MvPolynomial (Fin m) (PowerSeries R)) {t : Finset (Fin m →₀ ℕ)},
        u.support ⊆ t → ∑ α ∈ u.support, monomial α (PowerSeries.coeff s (u.coeff α)) =
          ∑ α ∈ t, monomial α (PowerSeries.coeff s (u.coeff α)) := fun u {t} ht ↦
      Finset.sum_subset ht fun α _ hα ↦ by rw [notMem_support_iff.mp hα, map_zero, monomial_zero]
    rw [sub (f + g) support_add, sub f Finset.subset_union_left, sub g Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, add_apply, map_add, map_add]

private lemma coeff_psPolyCoeff {m : ℕ} {R : Type*} [CommRing R] (s : ℕ)
    (f : MvPolynomial (Fin m) (PowerSeries R)) (α : Fin m →₀ ℕ) :
    (psPolyCoeff s f).coeff α = PowerSeries.coeff s (f.coeff α) := by
  classical
  change (∑ β ∈ f.support, monomial β (PowerSeries.coeff s (f.coeff β))).coeff α = _
  rw [coeff_sum]; simp_rw [coeff_monomial]
  by_cases hα : α ∈ f.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    · intro habs; exact absurd hα habs
  · rw [Finset.sum_eq_zero fun β hβ ↦ by split_ifs with h <;> [exact absurd (h ▸ hβ) hα; rfl],
      notMem_support_iff.mp hα, map_zero]

private lemma psPolyCoeff_monomial {m : ℕ} {R : Type*} [CommRing R] (s : ℕ)
    (α : Fin m →₀ ℕ) (c : PowerSeries R) :
    psPolyCoeff s (monomial α c) = monomial α (PowerSeries.coeff s c) := by
  ext β; rw [coeff_psPolyCoeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp

private lemma psPolyCoeff_mul_map_C {m : ℕ} {R : Type*} [CommRing R] (s : ℕ)
    (f : MvPolynomial (Fin m) (PowerSeries R)) (g : MvPolynomial (Fin m) R) :
    psPolyCoeff s (f * MvPolynomial.map PowerSeries.C g) = psPolyCoeff s f * g := by
  induction f using MvPolynomial.induction_on' with
  | monomial α c =>
    induction g using MvPolynomial.induction_on' with
    | monomial β d =>
      rw [map_monomial, monomial_mul_monomial, psPolyCoeff_monomial, psPolyCoeff_monomial,
        monomial_mul_monomial, PowerSeries.coeff_mul_C]
    | add g₁ g₂ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
  | add f₁ f₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]

private lemma psPolyCoeff_mul_C_X_mul_map_C {m : ℕ} {R : Type*} [CommRing R] (s : ℕ)
    (f : MvPolynomial (Fin m) (PowerSeries R)) (g : MvPolynomial (Fin m) R) :
    psPolyCoeff s (f * (C PowerSeries.X * MvPolynomial.map PowerSeries.C g)) =
      match s with | 0 => 0 | n + 1 => psPolyCoeff n f * g := by
  induction f using MvPolynomial.induction_on' with
  | monomial α c =>
    induction g using MvPolynomial.induction_on' with
    | monomial β d =>
      rw [map_monomial, C_mul_monomial, monomial_mul_monomial, psPolyCoeff_monomial]
      cases s with
      | zero =>
        simp [← mul_assoc, PowerSeries.coeff_mul_C, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ n =>
        dsimp only; rw [psPolyCoeff_monomial, monomial_mul_monomial]
        congr 1; rw [← mul_assoc, PowerSeries.coeff_mul_C, mul_comm c, PowerSeries.coeff_succ_X_mul]
    | add g₁ g₂ h₁ h₂ => cases s <;> simp [map_add, mul_add, h₁, h₂]
  | add f₁ f₂ h₁ h₂ => cases s <;> simp [add_mul, map_add, h₁, h₂]

private lemma map_C_sub_sum_formalQuotRed_mem_formalQuotIdeal {m : ℕ} (k : ℕ) {R : Type*}
    [CommRing R] {G : Fin m → MvPolynomial (Fin m) R} (hG : ∀ i, (G i).totalDegree ≤ k)
    (p : MvPolynomial (Fin m) R) :
    MvPolynomial.map PowerSeries.C p -
        ∑ e : ReducedExp m k, C (formalQuotRed k G p e) * reducedMonomial e ∈
      formalQuotIdeal k G := by
  let D := p.totalDegree
  let monoms : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin m ↦ Finset.range (D + 1)).image
      (Finsupp.equivFunOnFinite.symm : (Fin m → ℕ) → (Fin m →₀ ℕ))
  let Q : Fin m → MvPolynomial (Fin m) (PowerSeries R) := fun i ↦
    ∑ α ∈ monoms, monomial α
      (PowerSeries.mk fun s ↦ (redQuoStep k i ((redStepOp k G)^[s] p)).coeff α)
  have hQ_ps : ∀ (i : Fin m) (s : ℕ),
      psPolyCoeff s (Q i) = redQuoStep k i ((redStepOp k G)^[s] p) := fun i s ↦ by
    ext α; rw [coeff_psPolyCoeff, coeff_sum]; simp_rw [coeff_monomial]
    by_cases hα : α ∈ monoms
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      · intro habs; exact absurd hα habs
    · rw [Finset.sum_eq_zero fun β hβ ↦ by
          split_ifs with h <;> [exact absurd (h ▸ hβ) hα; rfl], map_zero]
      symm; rw [← notMem_support_iff]; intro hsup; apply hα
      refine Finset.mem_image.mpr ⟨fun j ↦ α j, Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_range.mpr ?_, by ext j; rfl⟩
      have h1 : α j ≤ α.sum (fun _ n ↦ n) := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have := redQuoStep_totalDegree_bound k i ((redStepOp k G)^[s] p) α hsup
      have := totalDegree_redStepOp_iterate_le k hG s p; omega
  suffices hps : ∀ s : ℕ,
      psPolyCoeff s (MvPolynomial.map PowerSeries.C p -
          ∑ e : ReducedExp m k, C (formalQuotRed k G p e) * reducedMonomial e) =
        psPolyCoeff s (∑ i : Fin m, Q i * ((X i : MvPolynomial (Fin m) (PowerSeries R)) ^ k -
          C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i))) by
    have heq : MvPolynomial.map PowerSeries.C p -
          ∑ e : ReducedExp m k, C (formalQuotRed k G p e) * reducedMonomial e =
        ∑ i : Fin m, Q i * ((X i : MvPolynomial (Fin m) (PowerSeries R)) ^ k -
          C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i)) := by
      ext α s; simpa [coeff_psPolyCoeff] using congrArg (fun f : MvPolynomial (Fin m) R ↦ f.coeff α)
        (hps s)
    rw [heq]; exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  intro s
  have hrem_ps :
      psPolyCoeff s (∑ e : ReducedExp m k, C (formalQuotRed k G p e) * reducedMonomial e) =
        ∑ e : ReducedExp m k,
          C (redRemStep k ((redStepOp k G)^[s] p) e) * reducedMonomial e := by
    rw [map_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [reducedMonomial_def, C_mul_monomial, mul_one, psPolyCoeff_monomial, formalQuotRed_coeff,
      reducedMonomial_def, C_mul_monomial, mul_one]; rfl
  rw [map_sub, hrem_ps, map_sum]; simp_rw [mul_sub, map_sub]
  have hXk : ∀ i : Fin m,
      psPolyCoeff s (Q i * (X i : MvPolynomial (Fin m) (PowerSeries R)) ^ k) =
        redQuoStep k i ((redStepOp k G)^[s] p) * X i ^ k := fun i ↦ by
    rw [show (X i : MvPolynomial (Fin m) (PowerSeries R)) ^ k =
      MvPolynomial.map PowerSeries.C ((X i : MvPolynomial (Fin m) R) ^ k) by simp,
      psPolyCoeff_mul_map_C, hQ_ps]
  simp_rw [hXk, psPolyCoeff_mul_C_X_mul_map_C]
  cases s with
  | zero =>
    have hp0 : psPolyCoeff 0 (MvPolynomial.map PowerSeries.C p) = p := by
      ext α; rw [coeff_psPolyCoeff, coeff_map, PowerSeries.coeff_zero_C]
    simp only [sub_zero, hp0, Function.iterate_zero, id_eq]
    exact sub_eq_of_eq_add' (redDecomp_eq k p)
  | succ s =>
    have hps0 : psPolyCoeff (s + 1) (MvPolynomial.map PowerSeries.C p) = 0 := by
      ext α; simp [coeff_psPolyCoeff, coeff_map, PowerSeries.coeff_succ_C]
    simp only [hQ_ps, hps0, zero_sub, Finset.sum_sub_distrib]
    have hiter : (redStepOp k G)^[s + 1] p =
        ∑ i : Fin m, redQuoStep k i ((redStepOp k G)^[s] p) * G i := by
      rw [Function.iterate_succ_apply', redStepOp, LinearMap.sum_apply]; rfl
    rw [← hiter, (sub_eq_of_eq_add' (redDecomp_eq k ((redStepOp k G)^[s + 1] p))).symm]; abel

/-- Every `p : MvPolynomial (Fin m) (PowerSeries R)` is congruent modulo `formalQuotIdeal k G`
to its reduced-monomial expansion under `formalQuotRedPS k G`. -/
theorem sub_sum_formalQuotRedPS_mem_formalQuotIdeal {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    {G : Fin m → MvPolynomial (Fin m) R} (hG : ∀ i, (G i).totalDegree ≤ k)
    (p : MvPolynomial (Fin m) (PowerSeries R)) :
    p - ∑ e : ReducedExp m k, C (formalQuotRedPS k G p e) * reducedMonomial e ∈
      formalQuotIdeal k G := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [formalQuotRedPS_monomial]
    convert Ideal.mul_mem_left (formalQuotIdeal k G) (C c)
      (map_C_sub_sum_formalQuotRed_mem_formalQuotIdeal k hG (monomial α (1 : R))) using 1
    rw [mul_sub, map_monomial, PowerSeries.C.map_one, C_mul_monomial, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ by simp [mul_assoc]
  | add p q hp hq =>
    convert Ideal.add_mem (formalQuotIdeal k G) hp hq using 1
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; abel

private lemma formalQuotRed_mul_X_pow {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (p : MvPolynomial (Fin m) R) (i : Fin m)
    (e : ReducedExp m k) :
    formalQuotRed k G (p * X i ^ k) e = PowerSeries.X * formalQuotRed k G (p * G i) e := by
  suffices h : ∀ s (p : MvPolynomial (Fin m) R) (i : Fin m),
      PowerSeries.coeff s (formalQuotRed k G (p * X i ^ k) e) =
        PowerSeries.coeff s (PowerSeries.X * formalQuotRed k G (p * G i) e) from
    PowerSeries.ext fun s ↦ h s p i
  intro s; induction s with
  | zero =>
    intro p i
    rw [formalQuotRed_coeff, Function.iterate_zero, id_eq, X_pow_eq_monomial, coeff_mul_monomial',
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    refine ite_eq_right_iff.mpr fun hle ↦ absurd (e i).isLt (not_lt.mpr ?_)
    simpa using hle i
  | succ s ih =>
    intro p i
    rw [formalQuotRed_coeff, Function.iterate_succ_apply, ← formalQuotRed_coeff,
      PowerSeries.coeff_succ_X_mul]
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      have hex : ∃ j : Fin m, k ≤ (α + Finsupp.single i k) j := ⟨i, by simp⟩
      set j₀ := Fin.find (fun j : Fin m ↦ k ≤ (α + Finsupp.single i k) j) hex
      have hj₀_spec : k ≤ (α + Finsupp.single i k) j₀ := Fin.find_spec hex
      have hred : redStepOp k G (monomial (α + Finsupp.single i k) c) =
          monomial (α + Finsupp.single i k - Finsupp.single j₀ k) c * G j₀ := by
        rw [redStepOp, LinearMap.sum_apply, Finset.sum_eq_single j₀]
        · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, redQuoStep,
            liftMonomialLinear_monomial, hex, ↓reduceDIte]
          split_ifs with h1
          · rw [smul_monomial, smul_eq_mul, mul_one]
          · exact absurd rfl h1
        · intro r _ hne
          simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, redQuoStep,
            liftMonomialLinear_monomial, hex, ↓reduceDIte]
          split_ifs with h1
          · exact absurd h1.symm hne
          · rw [smul_zero, zero_mul]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hred]
      by_cases hij : j₀ = i
      · rw [hij, show α + Finsupp.single i k - Finsupp.single i k = α by
          ext r; by_cases hr : r = i
          · subst hr; simp
          · simp]
      · have hkj₀ : k ≤ α j₀ := by
          simpa [add_apply, Finsupp.single_eq_of_ne hij] using hj₀_spec
        set β := α - Finsupp.single j₀ k
        have h1 : α + Finsupp.single i k - Finsupp.single j₀ k = β + Finsupp.single i k := by
          ext r; by_cases hr : r = j₀
          · subst hr; simp only [β, Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hij, add_zero]
          · simp [β, hr]
        have h2 : β + Finsupp.single j₀ k = α := by
          ext r; by_cases hr : r = j₀
          · subst hr; simp [β, hkj₀]
          · simp [β, hr]
        rw [h1, show monomial (β + Finsupp.single i k) c * G j₀ =
              (monomial β c * G j₀) * X i ^ k by
            rw [X_pow_eq_monomial, mul_right_comm, monomial_mul_monomial, mul_one],
          show monomial α c * G i = (monomial β c * G i) * X j₀ ^ k by
            rw [← h2, X_pow_eq_monomial, mul_right_comm, monomial_mul_monomial, mul_one],
          ih (monomial β c * G j₀) i, ih (monomial β c * G i) j₀,
          mul_right_comm (monomial β c) (G j₀) (G i)]
    | add p q hp hq => simp only [add_mul, map_add, Pi.add_apply, hp, hq]

/-- `formalQuotRedPS k G` vanishes on `formalQuotIdeal k G`. -/
theorem formalQuotRedPS_eq_zero_of_mem_formalQuotIdeal {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    {G : Fin m → MvPolynomial (Fin m) R}
    {p : MvPolynomial (Fin m) (PowerSeries R)} (hp : p ∈ formalQuotIdeal k G) :
    formalQuotRedPS k G p = 0 := by
  rw [formalQuotIdeal_def] at hp
  obtain ⟨A, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  induction A i using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [show monomial α c = C c * MvPolynomial.map PowerSeries.C (monomial α (1 : R)) by
        rw [map_monomial, PowerSeries.C.map_one, C_mul_monomial, mul_one],
      mul_assoc, ← smul_eq_C_mul, map_smul, mul_sub, map_sub,
      show MvPolynomial.map PowerSeries.C (monomial α (1 : R)) *
            (X i : MvPolynomial (Fin m) (PowerSeries R)) ^ k =
          MvPolynomial.map PowerSeries.C (monomial α (1 : R) * X i ^ k) by simp,
      show MvPolynomial.map PowerSeries.C (monomial α (1 : R)) *
            (C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i)) =
          PowerSeries.X • MvPolynomial.map PowerSeries.C (monomial α (1 : R) * G i) by
        rw [smul_eq_C_mul, map_mul]; ring,
      map_smul, formalQuotRedPS_map_C, formalQuotRedPS_map_C]
    suffices formalQuotRed k G (monomial α (1 : R) * X i ^ k) -
        PowerSeries.X • formalQuotRed k G (monomial α (1 : R) * G i) = 0 by rw [this, smul_zero]
    funext e; exact sub_eq_zero.mpr (formalQuotRed_mul_X_pow k G (monomial α 1) i e)
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

/-- **Freeness / linear independence**: if a `PowerSeries R`-linear combination of reduced
monomials lies in `formalQuotIdeal k G`, then all its coefficients vanish. -/
theorem eq_zero_of_sum_reducedMonomial_mem_formalQuotIdeal {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    {G : Fin m → MvPolynomial (Fin m) R} {c : ReducedExp m k → PowerSeries R}
    (hc : ∑ e : ReducedExp m k, C (c e) * reducedMonomial e ∈ formalQuotIdeal k G) :
    c = 0 := by
  have h0 := formalQuotRedPS_eq_zero_of_mem_formalQuotIdeal k hc
  funext e
  have he := congrFun h0 e
  simp only [map_sum, ← smul_eq_C_mul, map_smul, formalQuotRedPS_reducedMonomial,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Finset.sum_eq_single e] at he
  · simpa using he
  · intro e' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Congruence and multiplicativity of `formalQuotRedPS k G`. -/
theorem formalQuotRedPS_mul_eq {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    {G : Fin m → MvPolynomial (Fin m) R} (hG : ∀ i, (G i).totalDegree ≤ k)
    (p q : MvPolynomial (Fin m) (PowerSeries R)) :
    formalQuotRedPS k G (p * q) =
      ∑ e : ReducedExp m k,
        formalQuotRedPS k G q e • formalQuotRedPS k G (p * reducedMonomial e) := by
  have hmem : p * q - ∑ e : ReducedExp m k, C (formalQuotRedPS k G q e) * (p * reducedMonomial e) ∈
      formalQuotIdeal k G := by
    convert Ideal.mul_mem_left (formalQuotIdeal k G) p
      (sub_sum_formalQuotRedPS_mem_formalQuotIdeal k hG q) using 1
    rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun e _ ↦ by ring
  have h0 := formalQuotRedPS_eq_zero_of_mem_formalQuotIdeal k hmem
  rw [map_sub, sub_eq_zero, map_sum] at h0; rw [h0]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [← smul_eq_C_mul, map_smul]

/-- Multiplication matrix of `g : MvPolynomial (Fin m) (PowerSeries R)` on the free
`PowerSeries R`-module `MvPolynomial (Fin m) (PowerSeries R) ⧸ formalQuotIdeal k G` in the
basis `{reducedMonomial e}`. -/
noncomputable def formalQuotMulMatrix {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (g : MvPolynomial (Fin m) (PowerSeries R)) :
    Matrix (ReducedExp m k) (ReducedExp m k) (PowerSeries R) :=
  Matrix.of fun e₁ e₂ ↦ formalQuotRedPS k G (g * reducedMonomial e₂) e₁

theorem formalQuotMulMatrix_def {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (g : MvPolynomial (Fin m) (PowerSeries R)) :
    formalQuotMulMatrix k G g =
      Matrix.of fun e₁ e₂ ↦ formalQuotRedPS k G (g * reducedMonomial e₂) e₁ := by
  unfold formalQuotMulMatrix; rfl

@[simp]
theorem formalQuotMulMatrix_apply {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (g : MvPolynomial (Fin m) (PowerSeries R))
    (e₁ e₂ : ReducedExp m k) :
    formalQuotMulMatrix k G g e₁ e₂ = formalQuotRedPS k G (g * reducedMonomial e₂) e₁ := by
  unfold formalQuotMulMatrix; rfl

@[simp]
theorem formalQuotMulMatrix_zero {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) :
    formalQuotMulMatrix k G 0 = 0 :=
  Matrix.ext fun _ _ ↦ by simp [formalQuotMulMatrix_apply]

/-- Multiplication by `1` in the formal quotient acts as the identity matrix. -/
@[simp]
theorem formalQuotMulMatrix_one {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) :
    formalQuotMulMatrix k G 1 = 1 :=
  Matrix.ext fun e₁ e₂ ↦ by
    rw [formalQuotMulMatrix_apply, one_mul, formalQuotRedPS_reducedMonomial, Matrix.one_apply]
    by_cases h : e₁ = e₂
    · subst h; simp
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), Pi.single_eq_of_ne h]

/-- `formalQuotMulMatrix k G` is additive in the multiplier polynomial. -/
theorem formalQuotMulMatrix_add {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (g₁ g₂ : MvPolynomial (Fin m) (PowerSeries R)) :
    formalQuotMulMatrix k G (g₁ + g₂) =
      formalQuotMulMatrix k G g₁ + formalQuotMulMatrix k G g₂ :=
  Matrix.ext fun e₁ e₂ ↦ by simp [formalQuotMulMatrix_apply, add_mul]

/-- `formalQuotMulMatrix k G` preserves differences in the multiplier polynomial. -/
theorem formalQuotMulMatrix_sub {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (g₁ g₂ : MvPolynomial (Fin m) (PowerSeries R)) :
    formalQuotMulMatrix k G (g₁ - g₂) =
      formalQuotMulMatrix k G g₁ - formalQuotMulMatrix k G g₂ :=
  Matrix.ext fun e₁ e₂ ↦ by simp [formalQuotMulMatrix_apply, sub_mul]

/-- `formalQuotMulMatrix k G` is `PowerSeries R`-linear with respect to constant-polynomial
multiplication. -/
theorem formalQuotMulMatrix_smul {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (c : PowerSeries R)
    (g : MvPolynomial (Fin m) (PowerSeries R)) :
    formalQuotMulMatrix k G (C c * g) = c • formalQuotMulMatrix k G g :=
  Matrix.ext fun e₁ e₂ ↦ by
    rw [formalQuotMulMatrix_apply, mul_assoc, ← smul_eq_C_mul, map_smul]; simp

/-- When each `G i` has total degree at most `k`, `formalQuotMulMatrix k G` is multiplicative. -/
theorem formalQuotMulMatrix_mul {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    {G : Fin m → MvPolynomial (Fin m) R} (hG : ∀ i, (G i).totalDegree ≤ k)
    (g₁ g₂ : MvPolynomial (Fin m) (PowerSeries R)) :
    formalQuotMulMatrix k G (g₁ * g₂) =
      formalQuotMulMatrix k G g₁ * formalQuotMulMatrix k G g₂ :=
  Matrix.ext fun e₁ e₂ ↦ by
    rw [formalQuotMulMatrix_apply, mul_assoc, formalQuotRedPS_mul_eq k hG, Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, formalQuotMulMatrix_apply]
    exact Finset.sum_congr rfl fun e₃ _ ↦
      mul_comm (formalQuotRedPS k G (g₂ * reducedMonomial e₂) e₃) _

/-- Elements of `formalQuotIdeal k G` act as the zero matrix under `formalQuotMulMatrix k G`. -/
theorem formalQuotMulMatrix_eq_zero_of_mem_formalQuotIdeal {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    {G : Fin m → MvPolynomial (Fin m) R}
    {g : MvPolynomial (Fin m) (PowerSeries R)} (hg : g ∈ formalQuotIdeal k G) :
    formalQuotMulMatrix k G g = 0 :=
  Matrix.ext fun e₁ e₂ ↦ by
    rw [formalQuotMulMatrix_apply,
      formalQuotRedPS_eq_zero_of_mem_formalQuotIdeal k (Ideal.mul_mem_right _ _ hg)]; rfl

/-- `formalQuotMulMatrix` commutes with coefficient-ring homomorphisms via `PowerSeries.map`. -/
theorem map_formalQuotMulMatrix {m : ℕ} (k : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (G : Fin m → MvPolynomial (Fin m) R)
    (g : MvPolynomial (Fin m) (PowerSeries R)) :
    (formalQuotMulMatrix k G g).map (PowerSeries.map φ) =
      formalQuotMulMatrix k (fun i ↦ MvPolynomial.map φ (G i))
        (MvPolynomial.map (PowerSeries.map φ) g) :=
  Matrix.ext fun e₁ e₂ ↦ by
    simp only [Matrix.map_apply, formalQuotMulMatrix_apply]
    rw [map_formalQuotRedPS, map_mul, map_reducedMonomial]

/-- For a deformation `g = 1 - t H(z)`, the constant term of `(formalQuotMulMatrix k G g).det`
is `1`. -/
theorem constantCoeff_formalQuotMulMatrix_one_sub_X_mul {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (G : Fin m → MvPolynomial (Fin m) R) (H : MvPolynomial (Fin m) R) :
    PowerSeries.constantCoeff
      ((formalQuotMulMatrix k G
        (1 - C PowerSeries.X * MvPolynomial.map PowerSeries.C H)).det) = 1 := by
  rw [RingHom.map_det, formalQuotMulMatrix_sub, formalQuotMulMatrix_one,
    formalQuotMulMatrix_smul]
  have hmat : ((1 : Matrix (ReducedExp m k) (ReducedExp m k) (PowerSeries R)) -
      (PowerSeries.X : PowerSeries R) •
        formalQuotMulMatrix k G (MvPolynomial.map PowerSeries.C H)).map
          PowerSeries.constantCoeff = 1 := Matrix.ext fun e₁ e₂ ↦ by
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero, Matrix.one_apply]
    by_cases h : e₁ = e₂
    · subst h; simp
    · simp [h]
  change (((1 : Matrix (ReducedExp m k) (ReducedExp m k) (PowerSeries R)) -
      (PowerSeries.X : PowerSeries R) •
        formalQuotMulMatrix k G (MvPolynomial.map PowerSeries.C H)).map
          PowerSeries.constantCoeff).det = 1
  rw [hmat, Matrix.det_one]

end FormalQuotient

end

end MvPolynomial
