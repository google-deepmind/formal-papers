module

public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Stability

/-!
# Symmetric-Power Plethysm and Schur Coordinates

Foundational theory of the symmetric-power plethysm $h_d[h_k]$ and its $\mathrm{GL}_n(\mathbb{C})$
realization $\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^n))$: symmetry, homogeneity of degree $dk$,
boundary values, stability, diagonal-torus character, weight bounds, complete reducibility into
Weyl modules, positivity of integral Schur-basis coordinates, stabilization to `plethysmCoeff`,
universal semiring Schur expansion, Jacobi bialternant extraction, and concrete witnesses for
$h_2[h_2] = s_{(4)} + s_{(2,2)}$.

## Main declarations

- `PaperLib.RepresentationTheory.SymmetricGroup.hsymmPlethysm` (`_def`, `_eq_sum`, `map_`,
  `rename_`, `eval_`, `isSymmetric_`, `isHomogeneous_`, `_mem_symmetricHomogeneousSubmodule`,
  `_zero_{left,right}`, `_one_{left,right}`, `aeval_snoc_zero_`, `aeval_restrict_`).
- `PaperLib.RepresentationTheory.SymmetricGroup.symPlethysmRep`, `isPolynomialRep_symPlethysmRep`,
  `isRationalRep_symPlethysmRep`, `char_symPlethysmRep_diagonal`,
  `nonneg_and_sum_eq_of_weightSpace_symPlethysmRep_ne_bot`, `symPlethysmMult` (`_def`,
  `_eq_zero_of_lt_colLen`, `_eq_zero_of_card_ne`).
- `PaperLib.RepresentationTheory.SymmetricGroup.hsymmPlethysmSchurCoeff` (`_def`, `_nonneg`),
  `schurPolyBasis_repr_hsymmPlethysm_eq_intCast`,
  `hsymmPlethysm_eq_sum_symPlethysmMult_smul_schurPoly`, `symPlethysmMult_eq_schurPolyBasis_repr`,
  `intCast_symPlethysmMult_eq_hsymmPlethysmSchurCoeff`, `nonempty_equiv_symPlethysmRep_directSum`,
  `finrank_symPlethysmRep_eq_sum`.
- `PaperLib.RepresentationTheory.SymmetricGroup.symPlethysmMult_eq_of_le`, `plethysmCoeff` (`_def`,
  `_eq_zero_of_card_ne`), `symPlethysmMult_eq_plethysmCoeff`,
  `symPlethysmMult_eq_ite_plethysmCoeff`, `intCast_plethysmCoeff_eq_hsymmPlethysmSchurCoeff`,
  `hsymmPlethysm_eq_sum_plethysmCoeff_smul_schurPoly`, `hsymmPlethysm_mul_alternant`,
  `coeff_hsymmPlethysm_mul_alternant`.
- `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff_zero_{left,right}_{bot,of_ne_bot}`,
  `plethysmCoeff_bot_of_mul_eq_zero`, `plethysmCoeff_one_{left,right}_{indiscrete,of_ne}`,
  `plethysmCoeff_two_two_{row_four,three_one,two_two}`.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995
  (DOI `10.1093/oso/9780198534891.001.0001`).
- W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004
  (DOI `10.1007/978-1-4612-0979-9`).
- R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge Univ. Press, 1999
  (DOI `10.1017/cbo9780511609589`).
- M. Brion, *Stable properties of plethysm: on two conjectures of Foulkes*, Manuscripta Math. 80
  (1993), 347–371 (DOI `10.1007/bf03026558`).
- D. E. Littlewood, *The Theory of Group Characters and Matrix Representations of Groups*, AMS
  Chelsea, 2006 (DOI `10.1090/chel/357`).
-/

public section

namespace PaperLib.RepresentationTheory.SymmetricGroup

open CategoryTheory Finset Matrix MvPolynomial TauCeti YoungDiagram
open scoped DirectSum MonoidAlgebra TensorProduct

/-! ### Complete Homogeneous Plethysm Polynomials -/

section Polynomial

section Explicit
variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- **Complete homogeneous plethysm polynomial $h_d[h_k]$** over `R` in variables `σ`: evaluates
`h_d` in `Sym σ k` at the degree-`k` monomials `∏_{i ∈ s} X_i`. -/
noncomputable def hsymmPlethysm (d k : ℕ) : MvPolynomial σ R :=
  aeval (fun s : Sym σ k ↦ ((s : Multiset σ).map (X (R := R))).prod) (hsymm (Sym σ k) R d)

/-- Defining equation of `PaperLib.RepresentationTheory.SymmetricGroup.hsymmPlethysm`. -/
theorem hsymmPlethysm_def (d k : ℕ) :
    hsymmPlethysm σ R d k = aeval (fun s : Sym σ k ↦ ((s : Multiset σ).map (X (R := R))).prod)
      (hsymm (Sym σ k) R d) := (rfl)

/-- Explicit sum expansion of `hsymmPlethysm σ R d k` over `Sym (Sym σ k) d`. -/
theorem hsymmPlethysm_eq_sum (d k : ℕ) :
    hsymmPlethysm σ R d k = ∑ u : Sym (Sym σ k) d, ((u : Multiset (Sym σ k)).map
      (fun s : Sym σ k ↦ ((s : Multiset σ).map (X (R := R))).prod)).prod := by
  rw [hsymmPlethysm_def, MvPolynomial.hsymm, map_sum]
  exact sum_congr rfl fun u _ ↦ by
    rw [map_multiset_prod, Multiset.map_map]; simp [Function.comp_def]

end Explicit

variable {σ τ R S : Type*}

private theorem map_hom_hsymmPlethysm {F : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    [CommSemiring S] [FunLike F (MvPolynomial σ R) S] [RingHomClass F (MvPolynomial σ R) S]
    (φ : F) (d k : ℕ) :
    φ (hsymmPlethysm σ R d k) = ∑ u : Sym (Sym σ k) d, ((u : Multiset (Sym σ k)).map
      (fun s : Sym σ k ↦ ((s : Multiset σ).map (fun i ↦ φ (X i))).prod)).prod := by
  rw [hsymmPlethysm_eq_sum, map_sum]
  exact sum_congr rfl fun u _ ↦ by
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun s _ ↦ by
      simp only [Function.comp_apply, map_multiset_prod, Multiset.map_map])

/-- Changing scalars along a ring homomorphism preserves `hsymmPlethysm`. -/
@[simp, grind =]
theorem map_hsymmPlethysm [Fintype σ] [DecidableEq σ] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (d k : ℕ) : MvPolynomial.map f (hsymmPlethysm σ R d k) = hsymmPlethysm σ S d k :=
  by rw [map_hom_hsymmPlethysm, hsymmPlethysm_eq_sum]; simp only [map_X]

/-- Renaming variables along a bijection of finite alphabets preserves `hsymmPlethysm`. -/
@[simp, grind =]
theorem rename_hsymmPlethysm [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [CommSemiring R] (e : σ ≃ τ) (d k : ℕ) :
    rename e (hsymmPlethysm σ R d k) = hsymmPlethysm τ R d k := by
  rw [map_hom_hsymmPlethysm, hsymmPlethysm_eq_sum]
  refine Fintype.sum_equiv (Sym.equivCongr (Sym.equivCongr e)) _ _ fun u ↦ ?_
  rw [show (Sym.equivCongr (Sym.equivCongr e) u : Multiset (Sym τ k)) =
      (u : Multiset (Sym σ k)).map (Sym.equivCongr e) from Sym.coe_map u _, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun s _ ↦ by
    simp only [Function.comp_apply, rename_X]
    rw [show (Sym.equivCongr e s : Multiset τ) = (s : Multiset σ).map e from Sym.coe_map s e,
      Multiset.map_map]; rfl)

/-- Evaluating `hsymmPlethysm σ R d k` at `f : σ → R`. -/
theorem eval_hsymmPlethysm [Fintype σ] [DecidableEq σ] [CommSemiring R] (f : σ → R) (d k : ℕ) :
    eval f (hsymmPlethysm σ R d k) = ∑ u : Sym (Sym σ k) d,
      ((u : Multiset (Sym σ k)).map (fun s : Sym σ k ↦ ((s : Multiset σ).map f).prod)).prod := by
  simpa only [eval_X] using map_hom_hsymmPlethysm (eval f) d k

private theorem isHomogeneous_multiset_prod_const {α : Type*} [CommSemiring R]
    (g : α → MvPolynomial σ R) (k : ℕ) (hg : ∀ a, (g a).IsHomogeneous k) (m : Multiset α)
    {n : ℕ} (hn : m.card * k = n) : (m.map g).prod.IsHomogeneous n := by
  subst hn; induction m using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one σ R
  | cons a m ih => simpa [Nat.succ_mul, add_comm] using (hg a).mul ih

section Explicit
variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- **Symmetry of `hsymmPlethysm`**: permuting variables leaves $h_d[h_k]$ invariant. -/
theorem isSymmetric_hsymmPlethysm (d k : ℕ) : (hsymmPlethysm σ R d k).IsSymmetric :=
  fun e ↦ rename_hsymmPlethysm e d k

/-- **Homogeneity of `hsymmPlethysm`**: $h_d[h_k]$ is homogeneous of total degree $d \cdot k$. -/
theorem isHomogeneous_hsymmPlethysm (d k : ℕ) : (hsymmPlethysm σ R d k).IsHomogeneous (d * k) := by
  rw [hsymmPlethysm_eq_sum]
  exact IsHomogeneous.sum _ _ _ fun u _ ↦ isHomogeneous_multiset_prod_const
    (fun s : Sym σ k ↦ ((s : Multiset σ).map (X (R := R))).prod) k
    (fun s ↦ isHomogeneous_multiset_prod_const (X (R := R)) 1 (isHomogeneous_X R)
      (s : Multiset σ) ((mul_one _).trans s.property)) (u : Multiset (Sym σ k)) (congrArg
          (· * k) u.property)

/-- `hsymmPlethysm σ R d k` lies in `symmetricHomogeneousSubmodule σ R (d * k)`. -/
theorem hsymmPlethysm_mem_symmetricHomogeneousSubmodule (d k : ℕ) :
    hsymmPlethysm σ R d k ∈ symmetricHomogeneousSubmodule σ R (d * k) :=
  mem_symmetricHomogeneousSubmodule.mpr
    ⟨isSymmetric_hsymmPlethysm σ R d k, isHomogeneous_hsymmPlethysm σ R d k⟩

/-- Boundary case $d = 0$: $h_0[h_k] = 1$. -/
@[simp, grind =]
theorem hsymmPlethysm_zero_left (k : ℕ) : hsymmPlethysm σ R 0 k = 1 := by
  rw [hsymmPlethysm_def, hsymm_zero, map_one]

/-- Boundary case $k = 0$: $h_d[h_0] = 1$. -/
@[simp, grind =]
theorem hsymmPlethysm_zero_right (d : ℕ) : hsymmPlethysm σ R d 0 = 1 := by
  rw [hsymmPlethysm_eq_sum, Fintype.sum_unique]
  have hs (s : Sym σ 0) : ((s : Multiset σ).map (X (R := R))).prod = 1 := by
    have h0 : (s : Multiset σ) = 0 := Multiset.card_eq_zero.mp s.property; rw [h0]; simp
  simp only [hs, Multiset.map_const', Multiset.prod_replicate, one_pow]

/-- Boundary case $d = 1$: $h_1[h_k] = h_k$. -/
@[simp, grind =]
theorem hsymmPlethysm_one_left (k : ℕ) : hsymmPlethysm σ R 1 k = hsymm σ R k := by
  rw [hsymmPlethysm_def, hsymm_one, map_sum]; simp [MvPolynomial.hsymm]

/-- Boundary case $k = 1$: $h_d[h_1] = h_d$. -/
@[simp, grind =]
theorem hsymmPlethysm_one_right (d : ℕ) : hsymmPlethysm σ R d 1 = hsymm σ R d := by
  let e : σ ≃ Sym σ 1 := Equiv.ofBijective (fun x ↦ ⟨{x}, Multiset.card_singleton x⟩)
    ⟨fun _ _ h ↦ Multiset.singleton_inj.mp (congrArg Subtype.val h),
     fun s ↦ by obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp s.property; exact ⟨a, Sym.ext ha.symm⟩⟩
  rw [hsymmPlethysm_eq_sum, MvPolynomial.hsymm]
  refine (Fintype.sum_equiv (Sym.equivCongr e) _ _ fun u ↦ ?_).symm
  rw [show (Sym.equivCongr e u : Multiset (Sym σ 1)) = (u : Multiset σ).map e from
    Sym.coe_map u e, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by
    have hea : (e a : Multiset σ) = {a} := rfl; simp [Function.comp_apply, hea])

end Explicit

/-- **One-step stability**: setting the last variable to zero maps $h_d[h_k]$ on `n + 1` variables
to $h_d[h_k]$ on `n` variables. -/
theorem aeval_snoc_zero_hsymmPlethysm [CommSemiring R] (n d k : ℕ) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0) (hsymmPlethysm (Fin (n + 1)) R d k) =
      hsymmPlethysm (Fin n) R d k := by
  let ι₁ : Sym (Fin n) k → Sym (Fin (n + 1)) k := Sym.map Fin.castSucc
  have hι₁ : Function.Injective ι₁ := Sym.map_injective (Fin.castSucc_injective n) k
  rw [map_hom_hsymmPlethysm, hsymmPlethysm_eq_sum]; simp only [aeval_X]; symm
  refine sum_of_injOn (Sym.map ι₁) (Sym.map_injective hι₁ d).injOn (fun _ _ ↦ mem_univ _) ?_
    fun u _ ↦ ?_
  · intro u _ hu
    have ⟨s, hs, hlast⟩ : ∃ s ∈ u, Fin.last n ∈ s := by
      by_contra h; push Not at h
      obtain ⟨v, rfl⟩ : u ∈ Set.range (Sym.map ι₁) := (Sym.mem_range_map ι₁).mpr fun s hs ↦
        (Sym.mem_range_map _).mpr fun a ha ↦ by
          obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
          · exact ⟨j, rfl⟩
          · exact absurd ha (h s hs)
      exact hu ⟨v, mem_univ v, rfl⟩
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨s, hs,
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨Fin.last n, hlast, by simp⟩)⟩)
  · rw [show (Sym.map ι₁ u : Multiset (Sym (Fin (n + 1)) k)) = (u : Multiset (Sym (Fin n) k)).map ι₁
      from Sym.coe_map u _, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun s _ ↦ by
      simp only [Function.comp_apply, show (ι₁ s : Multiset (Fin (n + 1))) =
        (s : Multiset (Fin n)).map Fin.castSucc from Sym.coe_map s _, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ ↦ by simp))

/-- **Iterated stability**: for $n \le m$, setting trailing variables $X_n, \dots, X_{m-1}$ to zero
maps $h_d[h_k]$ on `m` variables to $h_d[h_k]$ on `n` variables. -/
theorem aeval_restrict_hsymmPlethysm [CommSemiring R] {n m : ℕ} (hnm : n ≤ m) (d k : ℕ) :
    aeval (fun i : Fin m ↦ if h : (i : ℕ) < n then (X ⟨i, h⟩ : MvPolynomial (Fin n) R) else 0)
      (hsymmPlethysm (Fin m) R d k) = hsymmPlethysm (Fin n) R d k := by
  let r (j : ℕ) (i : Fin j) : MvPolynomial (Fin n) R := if h : (i : ℕ) < n then X ⟨i, h⟩ else 0
  change aeval (r m) (hsymmPlethysm (Fin m) R d k) = _
  induction m, hnm using Nat.le_induction with
  | base => rw [show r n = X from funext fun i ↦ by simp [r, i.isLt], aeval_X_left_apply]
  | succ m hnm ih =>
    have hcomp : aeval (R := R) (r (m + 1)) = (aeval (R := R) (r m)).comp
        (aeval (R := R) (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0)) :=
      algHom_ext fun i ↦ by
        obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;> simp [r, Nat.not_lt.mpr hnm]
    rw [hcomp, AlgHom.comp_apply, aeval_snoc_zero_hsymmPlethysm, ih]

end Polynomial

/-! ### Representation-Level Plethysm on `GL (Fin n) ℂ` -/

section Representation

/-- **Symmetric-power plethysm representation** $\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^n))$
of $\mathrm{GL}_n(\mathbb{C})$. -/
noncomputable abbrev symPlethysmRep (n d k : ℕ) :
    Representation ℂ (GL (Fin n) ℂ) (Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ))) :=
  (symPowerRep ℂ n k).symmetricPower d

/-- The nested symmetric power $\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^n))$ is polynomial. -/
theorem isPolynomialRep_symPlethysmRep (n d k : ℕ) : IsPolynomialRep (symPlethysmRep n d k) :=
  (isPolynomialRep_symPowerRep n k).symmetricPower d

/-- The nested symmetric power $\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^n))$ is rational. -/
theorem isRationalRep_symPlethysmRep (n d k : ℕ) : IsRationalRep (symPlethysmRep n d k) :=
  (isPolynomialRep_symPlethysmRep n d k).isRationalRep

private theorem symPowerRep_diagGL_apply_symBasis {n k : ℕ} (t : Fin n → ℂˣ) (s : Sym (Fin n) k) :
    symPowerRep ℂ n k (GeneralLinearGroup.diagonal t) ((Pi.basisFun ℂ (Fin n)).symmetricPower k s) =
      ((s : Multiset (Fin n)).map (fun i ↦ (t i : ℂ))).prod •
        (Pi.basisFun ℂ (Fin n)).symmetricPower k s := by
  rw [Representation.symmetricPower_apply]
  exact Module.Basis.map_symmetricPower_of_apply (Pi.basisFun ℂ (Fin n))
    (stdRep ℂ n (GeneralLinearGroup.diagonal t))
    (fun i ↦ (t i : ℂ)) (stdRep_diagGL_apply_basisFun t) s

/-- **Diagonal torus character of `symPlethysmRep`**: the trace of `GeneralLinearGroup.diagonal t`
on $\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^n))$ equals $h_d[h_k](t)$. -/
theorem char_symPlethysmRep_diagonal (n d k : ℕ) (t : Fin n → ℂˣ) :
    Representation.character (V := Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ)))
        (symPlethysmRep n d k) (GeneralLinearGroup.diagonal t) =
      eval (fun i ↦ (t i : ℂ)) (hsymmPlethysm (Fin n) ℂ d k) := by
  rw [Representation.character, Representation.symmetricPower_apply,
    Module.Basis.trace_map_symmetricPower_of_apply ((Pi.basisFun ℂ (Fin n)).symmetricPower k)
      (symPowerRep ℂ n k (GeneralLinearGroup.diagonal t)) _ d
      (symPowerRep_diagGL_apply_symBasis t), eval_hsymmPlethysm]

private def plethysmWeight {n d k : ℕ} (u : Sym (Sym (Fin n) k) d) (i : Fin n) : ℕ :=
  ((u : Multiset (Sym (Fin n) k)).map (fun s : Sym (Fin n) k ↦ (s : Multiset (Fin n)).count i)).sum

private theorem sum_plethysmWeight {n d k : ℕ} (u : Sym (Sym (Fin n) k) d) :
    ∑ i : Fin n, plethysmWeight u i = d * k := by
  have haux (m : Multiset (Sym (Fin n) k)) :
      ∑ i : Fin n, (m.map (fun s : Sym (Fin n) k ↦ (s : Multiset (Fin n)).count i)).sum =
        m.card * k := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons s m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, sum_add_distrib, ih, Multiset.card_cons,
        Nat.succ_mul]
      rw [add_comm]; congr 1
      exact ((sum_subset (subset_univ _) fun i _ hi ↦
        Multiset.count_eq_zero_of_notMem (by simpa using hi)).symm.trans
        (Multiset.toFinset_sum_count_eq (s : Multiset (Fin n)))).trans s.property
  exact (haux (u : Multiset (Sym (Fin n) k))).trans (congrArg (· * k) u.property)

private theorem prod_eig_eq_weightChar {n d k : ℕ} (u : Sym (Sym (Fin n) k) d) (t : Fin n → ℂˣ) :
    ((u : Multiset (Sym (Fin n) k)).map
      (fun s : Sym (Fin n) k ↦ ((s : Multiset (Fin n)).map (fun i ↦ (t i : ℂ))).prod)).prod =
      ((weightChar ℂ (fun i ↦ (plethysmWeight u i : ℤ)) t : ℂˣ) : ℂ) := by
  have haux (m : Multiset (Sym (Fin n) k)) :
      (m.map (fun s : Sym (Fin n) k ↦ ((s : Multiset (Fin n)).map (fun i ↦ (t i : ℂ))).prod)).prod
        = ∏ i : Fin n, (t i : ℂ) ^
          (m.map (fun s : Sym (Fin n) k ↦ (s : Multiset (Fin n)).count i)).sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons s m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add,
        prod_mul_distrib]
      congr 1; rw [prod_multiset_map_count]
      exact prod_subset (subset_univ _)
        (f := fun i : Fin n ↦ (t i : ℂ) ^ (s : Multiset (Fin n)).count i) fun i _ hi ↦ by
          rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), pow_zero]
  rw [haux, weightChar_apply, torusCharacter_def, Units.coe_prod]
  exact prod_congr rfl fun i _ ↦ by rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl

/-- **Weight bounds for `symPlethysmRep`**: every weight `l : Fin n → ℤ` occurring in
$\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^n))$ has nonnegative coordinates summing to $dk$. -/
theorem nonneg_and_sum_eq_of_weightSpace_symPlethysmRep_ne_bot {n d k : ℕ} {l : Fin n → ℤ}
    (hl : weightSpace (W := SymmetricPower ℂ (Fin d) (SymmetricPower ℂ (Fin k) (Fin n → ℂ)))
      (symPlethysmRep n d k) l ≠ ⊥) :
    (∀ i, 0 ≤ l i) ∧ ∑ i, l i = (d * k : ℤ) := by
  let V := Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ))
  let b₂ := ((Pi.basisFun ℂ (Fin n)).symmetricPower k).symmetricPower d
  let wt : Sym (Sym (Fin n) k) d → Fin n → ℤ := fun u i ↦ (plethysmWeight u i : ℤ)
  have htop : ⨆ m ∈ Set.range wt, weightSpace (W := V) (symPlethysmRep n d k) m = ⊤ :=
    top_le_iff.mp <| by
      rw [← b₂.span_eq, Submodule.span_le]; rintro _ ⟨u, rfl⟩
      exact le_biSup (fun m ↦ weightSpace (W := V) (symPlethysmRep n d k) m)
        (Set.mem_range_self u) <| (mem_weightSpace_iff _ _ _).mpr fun t ↦ by
          rw [Representation.symmetricPower_apply, Module.Basis.map_symmetricPower_of_apply _
            (symPowerRep ℂ n k (GeneralLinearGroup.diagonal t)) _
            (symPowerRep_diagGL_apply_symBasis t) u, prod_eig_eq_weightChar u t]
  have ⟨u, hu⟩ : l ∈ Set.range wt := by
    by_contra hnot
    have hd := (iSupIndep_weightSpace (weightChar_injective_of_algebraRat (k := ℂ) (κ := Fin n))
      (W := V) (symPlethysmRep n d k)).disjoint_biSup hnot
    rw [htop, disjoint_top] at hd; exact hl hd
  subst hu; refine ⟨fun _ ↦ Int.natCast_nonneg _, ?_⟩
  change ∑ i : Fin n, (plethysmWeight u i : ℤ) = (d * k : ℤ); exact_mod_cast sum_plethysmWeight u

/-- **Intertwining multiplicity** of $\mathbb{S}^\mu(\mathbb{C}^n)$ in `symPlethysmRep n d k`. -/
noncomputable def symPlethysmMult (n d k : ℕ) (μ : YoungDiagram) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap (weylRepOfShape ℂ n μ) (symPlethysmRep n d k))

/-- Defining equation of `PaperLib.RepresentationTheory.SymmetricGroup.symPlethysmMult`. -/
theorem symPlethysmMult_def (n d k : ℕ) (μ : YoungDiagram) :
    symPlethysmMult n d k μ = Module.finrank ℂ
      (Representation.IntertwiningMap (weylRepOfShape ℂ n μ) (symPlethysmRep n d k)) := (rfl)

/-- If $\mu$ has strictly more than $n$ rows, `symPlethysmMult n d k μ = 0`. -/
theorem symPlethysmMult_eq_zero_of_lt_colLen {n d k : ℕ} {μ : YoungDiagram} (h : n < μ.colLen 0) :
    symPlethysmMult n d k μ = 0 := by
  have : Subsingleton (weylModuleOfShape ℂ n μ).toSubmodule := by
    rw [(weylModuleOfShape_eq_bot_iff ℂ n μ).mpr h, Subrepresentation.toSubmodule_bot]
    infer_instance
  have : Subsingleton
      (Representation.IntertwiningMap (weylRepOfShape ℂ n μ) (symPlethysmRep n d k)) :=
    ⟨fun _ _ ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero])⟩
  rw [symPlethysmMult_def]; exact Module.finrank_zero_of_subsingleton

end Representation

/-! ### Schur Coordinates, Multiplicity-Character Theorem, and Direct-Sum Decomposition -/

section SchurExpansion

private theorem sum_schurPoly_subtype_eq_sum {R : Type*} [CommSemiring R] {n m : ℕ}
    (c : m.Partition → R) :
    ∑ lam : {ν : m.Partition // ν.parts.card ≤ n}, c lam.val • schurPoly (Fin n) R lam.val =
      ∑ ν : m.Partition, c ν • schurPoly (Fin n) R ν := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun ν : m.Partition ↦ ν.parts.card ≤ n),
    Fintype.sum_eq_zero (fun ν : {ν : m.Partition // ¬ ν.parts.card ≤ n} ↦ _) fun ν ↦ by
      rw [schurPoly_eq_zero_of_card_lt ν.val
          (by simpa only [Fintype.card_fin] using not_le.mp ν.property),
        smul_zero], add_zero]

/-- **Integral Schur coordinate** of `hsymmPlethysm (Fin n) ℤ d k` at `lam`. -/
noncomputable def hsymmPlethysmSchurCoeff (n d k : ℕ)
    (lam : {ν : (d * k).Partition // ν.parts.card ≤ n}) : ℤ :=
  (schurPolyBasis (Fin n) ℤ (d * k)).repr
    ⟨hsymmPlethysm (Fin n) ℤ d k, hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ d k⟩
    ⟨lam.val, by simpa only [Fintype.card_fin] using lam.property⟩

/-- Defining equation of `PaperLib.RepresentationTheory.SymmetricGroup.hsymmPlethysmSchurCoeff`.
-/
theorem hsymmPlethysmSchurCoeff_def (n d k : ℕ)
    (lam : {ν : (d * k).Partition // ν.parts.card ≤ n}) :
    hsymmPlethysmSchurCoeff n d k lam = (schurPolyBasis (Fin n) ℤ (d * k)).repr
      ⟨hsymmPlethysm (Fin n) ℤ d k, hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ d k⟩
      ⟨lam.val, by simpa only [Fintype.card_fin] using lam.property⟩ := (rfl)

/-- Over any commutative ring `R`, `schurPolyBasis` coordinates of `hsymmPlethysm (Fin n) R d k`
are the casts of `hsymmPlethysmSchurCoeff`. -/
theorem schurPolyBasis_repr_hsymmPlethysm_eq_intCast {R : Type*} [CommRing R] (n d k : ℕ)
    (lam : {ν : (d * k).Partition // ν.parts.card ≤ Fintype.card (Fin n)}) :
    (schurPolyBasis (Fin n) R (d * k)).repr
      ⟨hsymmPlethysm (Fin n) R d k, hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) R d k⟩
      lam = (hsymmPlethysmSchurCoeff n d k
        ⟨lam.val, by simpa only [Fintype.card_fin] using lam.property⟩ : R) := by
  have hZ := congrArg (MvPolynomial.map (Int.castRingHom R) ∘ Subtype.val)
    ((schurPolyBasis (Fin n) ℤ (d * k)).sum_repr ⟨hsymmPlethysm (Fin n) ℤ d k,
      hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ d k⟩).symm
  simp only [Function.comp_apply, Submodule.coe_sum, Submodule.coe_smul, coe_schurPolyBasis,
    map_hsymmPlethysm, map_sum, map_zsmul, map_schurPoly, ← Int.cast_smul_eq_zsmul R] at hZ
  let c : (d * k).Partition → R := fun ν ↦
    if h : ν.parts.card ≤ n then (hsymmPlethysmSchurCoeff n d k ⟨ν, h⟩ : R) else 0
  have hR : hsymmPlethysm (Fin n) R d k = ∑ ν : (d * k).Partition, c ν • schurPoly (Fin n) R ν := by
    rw [hZ, ← sum_schurPoly_subtype_eq_sum c]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by rw [Fintype.card_fin]) _ _ fun ν ↦
      by simp [c, show ν.val.parts.card ≤ n by simpa only [Fintype.card_fin] using ν.property,
        hsymmPlethysmSchurCoeff_def]
  simpa [c, show lam.val.parts.card ≤ n by simpa only [Fintype.card_fin] using lam.property] using
    schurPolyBasis_repr_of_coe_eq_sum (p := ⟨hsymmPlethysm (Fin n) R d k,
      hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) R d k⟩) hR lam

private theorem eq_zero_of_forall_eval_units_eq_zero {n m : ℕ} {F : MvPolynomial (Fin n) ℂ}
    (hF : F.IsHomogeneous m) (h : ∀ t : Fin n → ℂˣ, eval (fun i ↦ (t i : ℂ)) F = 0) : F = 0 := by
  have hP : (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℂ)).IsHomogeneous n := by
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
      IsHomogeneous.prod univ (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℂ)) (fun _ ↦ 1)
        (fun i _ ↦ isHomogeneous_X ℂ i)
  refine (mul_eq_zero.mp ((hF.mul hP).eq_zero_of_forall_eval_eq_zero fun r ↦ ?_)).resolve_right
    (prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i)
  rw [map_mul]
  by_cases hr : ∀ i : Fin n, r i ≠ 0
  · rw [show eval r F = 0 by simpa using h (fun i ↦ Units.mk0 (r i) (hr i)), zero_mul]
  · push Not at hr; obtain ⟨i, hi⟩ := hr
    rw [map_prod, prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]

private theorem exists_equiv_weylRepOfShape_of_subrep {n d k : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin n) ℂ) W} (hρ : IsRationalRep ρ)
    (hwt : ∀ l, weightSpace ρ l ≠ ⊥ → (∀ i, 0 ≤ l i) ∧ ∑ i, l i = (d * k : ℤ))
    (U : Subrepresentation ρ) [U.toRepresentation.IsIrreducible] :
    ∃ lam : {ν : (d * k).Partition // ν.parts.card ≤ n},
      Nonempty (U.toRepresentation.Equiv (weylRepOfShape ℂ n (ofPartition lam.val))) := by
  have hU : IsRationalRep U.toRepresentation := by
    have : Module.Finite ℂ W := hρ.finite; have : Module.Finite ℂ U.toSubmodule := inferInstance
    refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun f u ↦ ?_
    obtain ⟨F, hF⟩ := f.exists_extend
    rw [show (fun g ↦ f (U.toRepresentation g u)) = fun g ↦ F (ρ g (u : W)) from
      funext fun g ↦ (LinearMap.congr_fun hF (U.toRepresentation g u)).symm]
    exact hρ.dual_apply_mem_rationalFunctions F u
  obtain ⟨l, ⟨e₁⟩⟩ := hU.exists_nonempty_equiv_rationalWeylRep
  obtain ⟨hnn, hsum⟩ := hwt l.val fun hbot ↦
    ((e₁.weightSpace_eq_bot_iff l.val).not.mpr (weightSpace_rationalWeylRep_self_ne_bot ℂ l)) <| by
      rw [Subrepresentation.weightSpace_toRepresentation, hbot, Submodule.comap_bot,
        Submodule.ker_subtype]
  have hpoly : l.IsPolynomial := (DominantWeight.isPolynomial_def l).mpr hnn
  have hcard : l.shape.card = d * k := by have := DominantWeight.natCast_card_shape hpoly; omega
  let lam : (d * k).Partition := l.shape.toPartition hcard
  have hof : ofPartition lam = l.shape := ofPartition_toPartition hcard
  let M (ν : YoungDiagram) := (weylModuleOfShape ℂ n ν).toSubmodule
  let _ (m : DominantWeight n) : AddCommGroup (M m.detShiftShape) := inferInstance
  let _ : AddCommGroup (M (ofPartition lam)) := inferInstance
  obtain ⟨e₂⟩ : Nonempty ((rationalWeylRep ℂ n l).Equiv (weylRepOfShape ℂ n (ofPartition lam))) :=
    IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
      (W := M l.detShiftShape) (W' := M (ofPartition lam)) (isRationalRep_rationalWeylRep n l)
      (isPolynomialRep_weylRepOfShape n (ofPartition lam)).isRationalRep fun t ↦ by
        have h2 (l' : DominantWeight n) (hl : l' = l) :
            Representation.character (V := M l'.detShiftShape) (rationalWeylRep ℂ n l')
                (GeneralLinearGroup.diagonal t) =
            Representation.character (V := M l.detShiftShape) (rationalWeylRep ℂ n l)
                (GeneralLinearGroup.diagonal t) :=
          by subst hl; rfl
        rw [← h2 (weightOfShape n l.shape) (weightOfShape_shape hpoly),
          char_rationalWeylRep_weightOfShape_diagonal ℂ n (DominantWeight.colLen_zero_shape_le l) t,
          char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
          char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, hof]
  exact ⟨⟨lam, by rw [← colLen_zero_ofPartition, hof]; exact DominantWeight.colLen_zero_shape_le l⟩,
    ⟨e₁.trans e₂⟩⟩

private theorem exists_equiv_directSum_weylRepOfShape (n d k : ℕ) :
    ∃ (m : ℕ) (f : Fin m → {ν : (d * k).Partition // ν.parts.card ≤ n}),
      Nonempty ((symPlethysmRep n d k).Equiv
        (Representation.directSum fun i : Fin m ↦ weylRepOfShape ℂ n (ofPartition (f i).val))) := by
  let V := Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ)); let _ : AddCommGroup V := inferInstance
  let ρ := symPlethysmRep n d k; have hρ : IsRationalRep ρ := isRationalRep_symPlethysmRep n d k
  have : IsSemisimpleModule ℂ[GL (Fin n) ℂ] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp <|
      IsRationalRep.isSemisimpleRepresentation (W := V) hρ
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  have : Module.Finite ℂ[GL (Fin n) ℂ] ρ.asModule := Module.Finite.of_restrictScalars_finite ℂ _ _
  obtain ⟨m, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[GL (Fin n) ℂ] ρ.asModule
  let U (i : Fin m) : Subrepresentation ρ := Subrepresentation.ofSubmodule' (S i)
  have hU_eq (i : Fin m) : (U i).asSubmodule = S i :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.apply_symm_apply (S i)
  have hU_irr (i : Fin m) : (U i).toRepresentation.IsIrreducible := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
    exact (Submodule.orderIsoMapComap ((U i).asModuleEquivAsSubmodule.trans
      (LinearEquiv.ofEq _ _ (hU_eq i)))).isSimpleOrder_iff.mpr
      (by convert (isSimpleModule_iff (R := ℂ[GL (Fin n) ℂ]) (M := ↥(S i))).1 (hS i))
  choose f hf using fun i : Fin m ↦ @exists_equiv_weylRepOfShape_of_subrep n d k V _ _ ρ hρ
    (fun _ hl ↦ nonneg_and_sum_eq_of_weightSpace_symPlethysmRep_ne_bot hl) (U i) (hU_irr i)
  let g (i : Fin m) := (hf i).some
  let _ (i : Fin m) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition (f i).val)).toSubmodule :=
    inferInstance
  let φ (i : Fin m) : S i ≃ₗ[ℂ[GL (Fin n) ℂ]] (U i).toRepresentation.asModule :=
    (LinearEquiv.ofEq _ _ (hU_eq i)).symm.trans (U i).asModuleEquivAsSubmodule.symm
  let e_as (i : Fin m) :=
    (φ i).restrictScalars ℂ ≪≫ₗ (U i).toRepresentation.asModuleEquiv ≪≫ₗ (g i).toLinearEquiv
  refine ⟨m, f, ⟨Representation.Equiv.mk (ρ.asModuleEquiv.symm ≪≫ₗ (e.restrictScalars ℂ) ≪≫ₗ
    DirectSum.congrLinearEquiv e_as) fun a ↦ LinearMap.ext fun x ↦ DirectSum.ext fun i ↦ ?_⟩⟩
  have hact : ρ.asModuleEquiv.symm (ρ a x) =
      MonoidAlgebra.single a (1 : ℂ) • ρ.asModuleEquiv.symm x := ρ.asModuleEquiv.injective <| by
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]; rfl
  change e_as i (e (ρ.asModuleEquiv.symm (ρ a x)) i) =
    weylRepOfShape ℂ n (ofPartition (f i).val) a (e_as i (e (ρ.asModuleEquiv.symm x) i))
  rw [hact, e.map_smul, DFinsupp.smul_apply]
  change (g i) ((U i).toRepresentation.asModuleEquiv (φ i (MonoidAlgebra.single a 1 • _))) = _
  rw [(φ i).map_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]
  exact LinearMap.congr_fun ((g i).isIntertwining' a) _

private theorem symPlethysmMult_eq_card_fiber_general {n d k m : ℕ}
    {f : Fin m → {ν : (d * k).Partition // ν.parts.card ≤ n}}
    (e : (symPlethysmRep n d k).Equiv
      (Representation.directSum fun i : Fin m ↦ weylRepOfShape ℂ n (ofPartition (f i).val)))
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    symPlethysmMult n d k μ = Nat.card {i : Fin m // ofPartition (f i).val = μ} := by
  classical
  let W (ν : YoungDiagram) := (weylModuleOfShape ℂ n ν).toSubmodule
  let _ (i : Fin m) : AddCommGroup (W (ofPartition (f i).val)) := inferInstance
  let _ : AddCommGroup (W μ) := inferInstance
  let A := Rep.of (X := W μ) (weylRepOfShape ℂ n μ)
  let B (i : Fin m) := Rep.of (X := W (ofPartition (f i).val))
    (weylRepOfShape ℂ n (ofPartition (f i).val))
  have (i : Fin m) : Module.Finite ℂ (A ⟶ B i) :=
    Module.Finite.equiv (Rep.homLinearEquiv A (B i)).symm
  have hdim (i : Fin m) :
      Module.finrank ℂ (A ⟶ B i) = if ofPartition (f i).val = μ then 1 else 0 := by
    rw [(Rep.homLinearEquiv A (B i)).finrank_eq]
    change Module.finrank ℂ (Representation.IntertwiningMap (weylRepOfShape ℂ n μ)
      (weylRepOfShape ℂ n (ofPartition (f i).val))) = _
    have : (weylRepOfShape ℂ n μ).IsIrreducible := (isIrreducible_weylRepOfShape_iff _).mpr hμ
    have : (weylRepOfShape ℂ n (ofPartition (f i).val)).IsIrreducible :=
      (isIrreducible_weylRepOfShape_iff _).mpr (by rw [colLen_zero_ofPartition]; exact
          (f i).property)
    by_cases h : ofPartition (f i).val = μ
    · rw [ite_eq_left h, h]; exact Representation.IsIrreducible.finrank_intertwiningMap_self _
    · rw [ite_eq_right h]
      have : IsEmpty ((weylRepOfShape ℂ n μ).Equiv (weylRepOfShape ℂ n (ofPartition (f i).val))) :=
        ⟨fun eqv ↦ h ((nonempty_equiv_weylRepOfShape_iff ℂ hμ).mp ⟨eqv⟩).symm⟩
      exact Module.finrank_zero_of_subsingleton
  rw [symPlethysmMult_def,
    ← (Rep.homLinearEquiv A (Rep.of (X := Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ)))
      (symPlethysmRep n d k))).finrank_eq,
    (Linear.homCongr ℂ (Iso.refl A) (Rep.mkIso e)).finrank_eq,
    (Rep.homDirectSumLinearEquiv A B).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [hdim, sum_boole, Nat.cast_id]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- If $|\mu| \neq d \cdot k$, then `symPlethysmMult n d k μ = 0`. -/
theorem symPlethysmMult_eq_zero_of_card_ne {n d k : ℕ} {μ : YoungDiagram} (h : μ.card ≠ d * k) :
    symPlethysmMult n d k μ = 0 := by
  by_cases hrow : μ.colLen 0 ≤ n
  · obtain ⟨m, f, ⟨e⟩⟩ := exists_equiv_directSum_weylRepOfShape n d k
    rw [symPlethysmMult_eq_card_fiber_general e hrow]
    have : IsEmpty {i : Fin m // ofPartition (f i).val = μ} :=
      ⟨fun ⟨i, heq⟩ ↦ h (heq ▸ card_ofPartition (f i).val)⟩
    simp
  · exact symPlethysmMult_eq_zero_of_lt_colLen (Nat.lt_of_not_le hrow)

/-- **Schur polynomial expansion of `hsymmPlethysm` over `ℂ`**: the multiplicity of
$\mathbb{S}^\lambda(\mathbb{C}^n)$ in `symPlethysmRep n d k` is the coefficient of $s_\lambda$. -/
theorem hsymmPlethysm_eq_sum_symPlethysmMult_smul_schurPoly (n d k : ℕ) :
    hsymmPlethysm (Fin n) ℂ d k = ∑ lam : {ν : (d * k).Partition // ν.parts.card ≤ n},
      (symPlethysmMult n d k (ofPartition lam.val) : ℂ) • schurPoly (Fin n) ℂ lam.val := by
  classical
  obtain ⟨m, f, ⟨e⟩⟩ := exists_equiv_directSum_weylRepOfShape n d k
  let V := Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ)); let _ : AddCommGroup V := inferInstance
  let _ (i : Fin m) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition (f i).val)).toSubmodule :=
    inferInstance
  refine sub_eq_zero.mp (eq_zero_of_forall_eval_units_eq_zero
    ((isHomogeneous_hsymmPlethysm (Fin n) ℂ d k).sub (IsHomogeneous.sum _ _ _ fun lam _ ↦ by
      rw [smul_eq_C_mul]; exact (isHomogeneous_schurPoly (σ := Fin n) (R := ℂ) lam.val).C_mul _))
    fun t ↦ ?_)
  rw [map_sub, sub_eq_zero, ← char_symPlethysmRep_diagonal,
    congrFun (Representation.char_iso (V := V)
      (W := ⨁ i : Fin m, (weylModuleOfShape ℂ n (ofPartition (f i).val)).toSubmodule) e)
      (GeneralLinearGroup.diagonal t),
    Representation.char_directSum, map_sum]
  simp_rw [char_weylRepOfShape_ofPartition_diagonal, smul_eq_C_mul, map_mul, eval_C]
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun lam _ ↦ ?_
  rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2], sum_const, nsmul_eq_mul,
    symPlethysmMult_eq_card_fiber_general e (by rw [colLen_zero_ofPartition]; exact lam.property),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2; exact congrArg card (ext fun i ↦ by
    simp only [mem_filter, mem_univ, true_and, ofPartition_injective.eq_iff, Subtype.ext_iff])

/-- **Fundamental Multiplicity-Character Theorem (complex form)**: `symPlethysmMult` equals the
coordinate of `hsymmPlethysm (Fin n) ℂ d k` in `schurPolyBasis (Fin n) ℂ (d * k)`. -/
theorem symPlethysmMult_eq_schurPolyBasis_repr (n d k : ℕ) (lam : (d * k).Partition)
    (hlam : lam.parts.card ≤ n) :
    (symPlethysmMult n d k (ofPartition lam) : ℂ) = (schurPolyBasis (Fin n) ℂ (d * k)).repr
      ⟨hsymmPlethysm (Fin n) ℂ d k, hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℂ d k⟩
      ⟨lam, by simpa only [Fintype.card_fin] using hlam⟩ := by
  have hsum : hsymmPlethysm (Fin n) ℂ d k = ∑ ν : (d * k).Partition,
      (symPlethysmMult n d k (ofPartition ν) : ℂ) • schurPoly (Fin n) ℂ ν := by
    rw [hsymmPlethysm_eq_sum_symPlethysmMult_smul_schurPoly,
      sum_schurPoly_subtype_eq_sum (fun ν ↦ (symPlethysmMult n d k (ofPartition ν) : ℂ))]
  exact (schurPolyBasis_repr_of_coe_eq_sum (p := ⟨hsymmPlethysm (Fin n) ℂ d k,
    hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℂ d k⟩) hsum
    ⟨lam, by simpa only [Fintype.card_fin] using hlam⟩).symm

/-- **Fundamental Multiplicity-Character Theorem (integral form)**: `hsymmPlethysmSchurCoeff` over
`ℤ` equals `symPlethysmMult`. -/
theorem intCast_symPlethysmMult_eq_hsymmPlethysmSchurCoeff (n d k : ℕ)
    (lam : {ν : (d * k).Partition // ν.parts.card ≤ n}) :
    (symPlethysmMult n d k (ofPartition lam.val) : ℤ) = hsymmPlethysmSchurCoeff n d k lam :=
  Int.cast_injective (α := ℂ) <| by
    rw [Int.cast_natCast, symPlethysmMult_eq_schurPolyBasis_repr n d k lam.val lam.property,
      schurPolyBasis_repr_hsymmPlethysm_eq_intCast]

/-- **Positivity of Schur coordinates**: every integral Schur coordinate of $h_d[h_k]$ is `≥ 0`. -/
theorem hsymmPlethysmSchurCoeff_nonneg (n d k : ℕ)
    (lam : {ν : (d * k).Partition // ν.parts.card ≤ n}) :
    0 ≤ hsymmPlethysmSchurCoeff n d k lam := by
  rw [← intCast_symPlethysmMult_eq_hsymmPlethysmSchurCoeff]; exact Int.natCast_nonneg _

/-- **Direct-sum decomposition of `symPlethysmRep`**: $\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^n))$
decomposes into Weyl modules $\mathbb{S}^\lambda(\mathbb{C}^n)$ with multiplicity
`symPlethysmMult`. -/
theorem nonempty_equiv_symPlethysmRep_directSum (n d k : ℕ) :
    Nonempty ((symPlethysmRep n d k).Equiv
      (Representation.directSum fun lam : {ν : (d * k).Partition // ν.parts.card ≤ n} ↦
        Representation.directSum fun _ : Fin (symPlethysmMult n d k (ofPartition lam.val)) ↦
          weylRepOfShape ℂ n (ofPartition lam.val))) := by
  let ι := {ν : (d * k).Partition // ν.parts.card ≤ n}
  let M (lam : ι) := (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule
  let _ : AddCommGroup (Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ))) := inferInstance
  let _ (lam : ι) : AddCommGroup (M lam) := inferInstance
  let _ (lam : ι) : AddCommGroup (⨁ _ : Fin (symPlethysmMult n d k (ofPartition lam.val)), M lam) :=
    inferInstance
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ))) (isRationalRep_symPlethysmRep n d k)
    (IsRationalRep.directSum (ι := ι) fun lam ↦ IsRationalRep.directSum fun _ ↦
      (isPolynomialRep_weylRepOfShape n (ofPartition lam.val)).isRationalRep) fun t ↦ ?_
  rw [char_symPlethysmRep_diagonal, hsymmPlethysm_eq_sum_symPlethysmMult_smul_schurPoly,
    map_sum, Representation.char_directSum]
  exact sum_congr rfl fun lam _ ↦ by
    rw [Representation.char_directSum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      char_weylRepOfShape_ofPartition_diagonal, smul_eq_C_mul, map_mul, eval_C]

/-- **Dimension identity**: $\mathrm{multichoose}(\mathrm{multichoose}(n, k), d) =
\sum_{\lambda \vdash dk} \mathrm{mult}_\lambda \cdot \dim_{\mathbb{C}}
\mathbb{S}^\lambda(\mathbb{C}^n)$. -/
theorem finrank_symPlethysmRep_eq_sum (n d k : ℕ) :
    Nat.multichoose (Nat.multichoose n k) d = ∑ lam : {ν : (d * k).Partition // ν.parts.card ≤ n},
      symPlethysmMult n d k (ofPartition lam.val) *
        Module.finrank ℂ (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule := by
  let ι := {ν : (d * k).Partition // ν.parts.card ≤ n}
  let M (lam : ι) := (weylModuleOfShape ℂ n (ofPartition lam.val)).toSubmodule
  let _ (lam : ι) : AddCommGroup (M lam) := inferInstance
  let _ (lam : ι) : AddCommGroup (⨁ _ : Fin (symPlethysmMult n d k (ofPartition lam.val)), M lam) :=
    inferInstance
  obtain ⟨e⟩ := nonempty_equiv_symPlethysmRep_directSum n d k
  have hlhs : Module.finrank ℂ (Sym[ℂ]^d (Sym[ℂ]^k (Fin n → ℂ))) =
      Nat.multichoose (Nat.multichoose n k) d := by
    rw [SymmetricPower.finrank_eq, SymmetricPower.finrank_eq, Module.finrank_fin_fun]
  rw [← hlhs, e.toLinearEquiv.finrank_eq, Module.finrank_directSum]
  exact sum_congr rfl fun lam _ ↦ by
    rw [Module.finrank_directSum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end SchurExpansion

/-! ### Variable-Count Stabilization and Stable Plethysm Coefficients -/

section Stabilization

private theorem symPlethysmMult_succ_eq {n d k : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    symPlethysmMult (n + 1) d k μ = symPlethysmMult n d k μ := by
  by_cases hcard : μ.card = d * k
  · let lam : (d * k).Partition := μ.toPartition hcard
    have hof : ofPartition lam = μ := ofPartition_toPartition hcard
    have hparts : lam.parts.card ≤ n := by rwa [← colLen_zero_ofPartition, hof]
    have hexp : hsymmPlethysm (Fin (n + 1)) ℂ d k = ∑ ν : (d * k).Partition,
        (symPlethysmMult (n + 1) d k (ofPartition ν) : ℂ) • schurPoly (Fin (n + 1)) ℂ ν := by
      rw [hsymmPlethysm_eq_sum_symPlethysmMult_smul_schurPoly,
        sum_schurPoly_subtype_eq_sum (fun ν ↦ (symPlethysmMult (n + 1) d k (ofPartition ν) : ℂ))]
    have hsnoc := congrArg (aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0)) hexp
    rw [aeval_snoc_zero_hsymmPlethysm, map_sum] at hsnoc
    have hrepr := schurPolyBasis_repr_of_coe_eq_sum (p := ⟨hsymmPlethysm (Fin n) ℂ d k,
        hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℂ d k⟩)
      (hsnoc.trans (sum_congr rfl fun ν _ ↦ by rw [map_smul, aeval_snoc_zero_schurPoly]))
      ⟨lam, by simpa only [Fintype.card_fin] using hparts⟩
    rw [← symPlethysmMult_eq_schurPolyBasis_repr n d k lam hparts] at hrepr
    rw [← hof]; exact (Nat.cast_injective (R := ℂ) hrepr).symm
  · rw [symPlethysmMult_eq_zero_of_card_ne hcard, symPlethysmMult_eq_zero_of_card_ne hcard]

/-- **Variable-count stabilization**: for $\ell(\mu) \le n \le m$,
`symPlethysmMult m d k μ = symPlethysmMult n d k μ`. -/
theorem symPlethysmMult_eq_of_le {m n d k : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hnm : n ≤ m) : symPlethysmMult m d k μ = symPlethysmMult n d k μ := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (symPlethysmMult_succ_eq (hμ.trans hnm)).trans ih

/-- **Stable plethysm coefficient** $p_\mu^{d, k}$: multiplicity of $\mathbb{S}^\mu(\mathbb{C}^n)$
in $\mathrm{Sym}^d(\mathrm{Sym}^k(\mathbb{C}^n))$ for any $n \ge \ell(\mu)$. -/
noncomputable def plethysmCoeff (d k : ℕ) (μ : YoungDiagram) : ℕ :=
  symPlethysmMult (μ.colLen 0) d k μ

/-- Defining equation of `PaperLib.RepresentationTheory.SymmetricGroup.plethysmCoeff`. -/
theorem plethysmCoeff_def (d k : ℕ) (μ : YoungDiagram) :
    plethysmCoeff d k μ = symPlethysmMult (μ.colLen 0) d k μ := (rfl)

/-- For $n \ge \ell(\mu)$, `symPlethysmMult n d k μ = plethysmCoeff d k μ`. -/
theorem symPlethysmMult_eq_plethysmCoeff {n d k : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    symPlethysmMult n d k μ = plethysmCoeff d k μ := symPlethysmMult_eq_of_le (le_refl _) hμ

/-- Exact value of `symPlethysmMult n d k μ` in terms of `plethysmCoeff d k μ`. -/
theorem symPlethysmMult_eq_ite_plethysmCoeff (n d k : ℕ) (μ : YoungDiagram) :
    symPlethysmMult n d k μ = if μ.colLen 0 ≤ n then plethysmCoeff d k μ else 0 := by
  by_cases hμ : μ.colLen 0 ≤ n
  · rw [ite_eq_left hμ, symPlethysmMult_eq_plethysmCoeff hμ]
  · rw [ite_eq_right hμ, symPlethysmMult_eq_zero_of_lt_colLen (Nat.lt_of_not_le hμ)]

/-- The stable plethysm coefficient vanishes whenever $|\mu| \neq d \cdot k$. -/
theorem plethysmCoeff_eq_zero_of_card_ne {d k : ℕ} {μ : YoungDiagram} (h : μ.card ≠ d * k) :
    plethysmCoeff d k μ = 0 := symPlethysmMult_eq_zero_of_card_ne h

/-- For a partition `lam` of `d * k` with at most `n` parts,
`(plethysmCoeff d k (ofPartition lam) : ℤ) = hsymmPlethysmSchurCoeff n d k lam`. -/
theorem intCast_plethysmCoeff_eq_hsymmPlethysmSchurCoeff (n d k : ℕ)
    (lam : {ν : (d * k).Partition // ν.parts.card ≤ n}) :
    (plethysmCoeff d k (ofPartition lam.val) : ℤ) = hsymmPlethysmSchurCoeff n d k lam := by
  rw [← symPlethysmMult_eq_plethysmCoeff (n :=
      n) (by rw [colLen_zero_ofPartition]; exact lam.property),
    intCast_symPlethysmMult_eq_hsymmPlethysmSchurCoeff]

/-- **Universal Schur expansion of $h_d[h_k]$** over any commutative semiring `R` and finite
alphabet `σ`: $h_d[h_k] = \sum_{\lambda \vdash dk} p_\lambda^{d,k} \cdot s_\lambda$. -/
theorem hsymmPlethysm_eq_sum_plethysmCoeff_smul_schurPoly (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommSemiring R] (d k : ℕ) :
    hsymmPlethysm σ R d k =
      ∑ lam : (d * k).Partition, (plethysmCoeff d k (ofPartition lam) : R) • schurPoly σ R lam := by
  have hN (n : ℕ) : hsymmPlethysm (Fin n) ℕ d k = ∑ lam : (d * k).Partition,
      plethysmCoeff d k (ofPartition lam) • schurPoly (Fin n) ℕ lam := by
    refine map_injective (Nat.castRingHom ℂ) Nat.cast_injective ?_
    rw [map_hsymmPlethysm, map_sum, hsymmPlethysm_eq_sum_symPlethysmMult_smul_schurPoly]
    refine (Fintype.sum_congr _ (fun lam : {ν : (d * k).Partition // ν.parts.card ≤ n} ↦
        (plethysmCoeff d k (ofPartition lam.val) : ℂ) • schurPoly (Fin n) ℂ lam.val) fun ν ↦ by
      rw [symPlethysmMult_eq_plethysmCoeff
          (by rw [colLen_zero_ofPartition]; exact ν.property)]).trans <|
      (sum_schurPoly_subtype_eq_sum (fun lam ↦ (plethysmCoeff d k (ofPartition lam) : ℂ))).trans
        (sum_congr rfl fun lam _ ↦ by rw [map_nsmul, map_schurPoly, ← Nat.cast_smul_eq_nsmul ℂ])
  have hren := congrArg (rename (Fintype.equivFin σ).symm ∘ MvPolynomial.map (Nat.castRingHom R))
    (hN (Fintype.card σ))
  simp only [Function.comp_apply, map_hsymmPlethysm, rename_hsymmPlethysm, map_sum] at hren
  exact hren.trans (sum_congr rfl fun lam _ ↦ by
    rw [map_nsmul, map_schurPoly, ← Nat.cast_smul_eq_nsmul R, map_smul, schurPoly_eq_rename,
      schurPoly_eq_rename, rename_diagramSchurPoly])

end Stabilization

/-! ### Jacobi Bialternant Extraction Formula -/

section Bialternant

private theorem perm_eq_one_of_strictAnti_comp {n : ℕ} {α β : Fin n → ℕ}
    (hα : StrictAnti α) (hβ : StrictAnti β) {τ : Equiv.Perm (Fin n)} (h : α ∘ τ = β) : τ = 1 := by
  have hm : StrictMono τ := fun i j hij ↦ hα.lt_iff_gt.mp (by simpa [← congrFun h] using hβ hij)
  have hs : StrictMono τ.symm := fun i j hij ↦ hm.lt_iff_lt.mp (by simpa using hij)
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have hle (σ : Equiv.Perm (Fin (n + 1))) (hσ : StrictMono σ) (i : Fin (n + 1)) : (i : ℕ) ≤ σ i :=
      Fin.induction (Nat.zero_le _) (fun _ ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih
        (hσ Fin.castSucc_lt_succ))) i
    ext i; simp only [Equiv.Perm.one_apply]
    exact Nat.le_antisymm (by have := hle τ.symm hs (τ i); simpa using this) (hle τ hm i)

/-- Over any commutative ring `R`, `hsymmPlethysm (Fin n) R d k * a_δ` equals the plethysm-weighted
sum of shifted alternants `a_{λ + δ}`. -/
theorem hsymmPlethysm_mul_alternant {R : Type*} [CommRing R] (n d k : ℕ) :
    hsymmPlethysm (Fin n) R d k * alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      ∑ lam : {ν : (d * k).Partition // ν.parts.card ≤ n},
        (plethysmCoeff d k (ofPartition lam.val) : R) •
          alternant (Fin n) R (fun j : Fin n ↦ (ofPartition lam.val).betaNumber n j) := by
  rw [hsymmPlethysm_eq_sum_plethysmCoeff_smul_schurPoly (Fin n) R d k,
    ← sum_schurPoly_subtype_eq_sum (fun lam ↦ (plethysmCoeff d k (ofPartition lam) : R)), sum_mul]
  exact Fintype.sum_congr _ _ fun lam ↦ by
    rw [smul_mul_assoc, schurPoly_eq_rename, rename_diagramSchurPoly,
      diagramSchurPoly_mul_alternant n (ofPartition lam.val)
        (by rw [colLen_zero_ofPartition]; exact lam.property)]

/-- **Jacobi bialternant extraction formula**: over any commutative ring `R`, for any Young diagram
`μ` with `μ.colLen 0 ≤ n`, the coefficient of $x^{\beta(\mu)}$ in
$h_d[h_k](x_0, \dots, x_{n-1}) \cdot a_\delta(x_0, \dots, x_{n-1})$ equals $p_\mu^{d, k}$ in `R`
(without needing to assume $|\mu| = dk$). -/
theorem coeff_hsymmPlethysm_mul_alternant {R : Type*} [CommRing R] (n d k : ℕ)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (hsymmPlethysm (Fin n) R d k *
        alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))).coeff
        (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ μ.betaNumber n j)) =
      (plethysmCoeff d k μ : R) := by
  classical
  let β (ν : YoungDiagram) : Fin n → ℕ := fun j ↦ ν.betaNumber n j
  let emb := (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).symm
  have hcoeff_alt (lam : {ν : (d * k).Partition // ν.parts.card ≤ n}) :
      (alternant (Fin n) R (β (ofPartition lam.val))).coeff (emb (β μ)) =
        if ofPartition lam.val = μ then 1 else 0 := by
    have hlam : (ofPartition lam.val).colLen 0 ≤ n := by
        rw [colLen_zero_ofPartition]; exact lam.property
    have honly (τ : Equiv.Perm (Fin n)) (hτ : ⇑(emb (β μ)) ∘ ⇑τ = β (ofPartition lam.val)) :
        τ = 1 ∧ ofPartition lam.val = μ := by
      have hτ' : β μ ∘ τ = β (ofPartition lam.val) := by simpa [emb] using hτ
      have h1 := perm_eq_one_of_strictAnti_comp (μ.strictAnti_betaNumber n)
        ((ofPartition lam.val).strictAnti_betaNumber n) hτ'
      subst h1; exact ⟨rfl, eq_of_betaNumber_eq hlam hμ fun i hi ↦ (congrFun hτ' ⟨i, hi⟩).symm⟩
    rw [coeff_alternant]
    by_cases heq : ofPartition lam.val = μ
    · rw [ite_eq_left heq, sum_eq_single 1]
      · simp
      · exact fun τ hτ hne ↦ absurd (honly τ (mem_filter.mp hτ).2).1 hne
      · exact fun h ↦ absurd (mem_filter.mpr ⟨mem_univ _, by funext j; simp [emb, β, heq]⟩) h
    · rw [ite_eq_right heq]
      exact sum_eq_zero fun τ hτ ↦ absurd (honly τ (mem_filter.mp hτ).2).2 heq
  change (hsymmPlethysm (Fin n) R d k * _).coeff (emb (β μ)) = _
  rw [hsymmPlethysm_mul_alternant, coeff_sum,
    sum_congr rfl fun lam _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, hcoeff_alt lam, smul_eq_mul]]
  by_cases hcard : μ.card = d * k
  · let lam₀ : {ν : (d * k).Partition // ν.parts.card ≤ n} :=
      ⟨μ.toPartition hcard, by rw [← colLen_zero_ofPartition, ofPartition_toPartition]; exact hμ⟩
    rw [sum_eq_single lam₀ (fun lam _ hne ↦ by
        simp [show ofPartition lam.val ≠ μ from fun h ↦ hne <| Subtype.ext <|
          ofPartition_injective (h.trans (ofPartition_toPartition hcard).symm)])
      (fun h ↦ absurd (mem_univ lam₀) h)]
    simp [lam₀]
  · rw [plethysmCoeff_eq_zero_of_card_ne hcard, Nat.cast_zero]
    exact sum_eq_zero fun lam _ ↦ by
      simp [show ofPartition lam.val ≠ μ from fun h ↦ hcard (by rw [← h, card_ofPartition])]

end Bialternant

/-! ### Small-Case Evaluations and Concrete Witnesses -/

section SmallCases

private theorem plethysmCoeff_of_eq_hsymm {d k m : ℕ} {μ₀ : YoungDiagram} (hm : d * k = m)
    (hμ₀ : ofPartition (Nat.Partition.indiscrete m) = μ₀)
    (hh : ∀ n, hsymmPlethysm (Fin n) ℤ d k = hsymm (Fin n) ℤ (d * k)) :
    plethysmCoeff d k μ₀ = 1 ∧ ∀ {μ : YoungDiagram}, μ ≠ μ₀ → plethysmCoeff d k μ = 0 := by
  classical
  let ind : (d * k).Partition := Nat.Partition.indiscrete (d * k)
  have hμ₀' : ofPartition ind = μ₀ := by subst hm; exact hμ₀
  have hind : ind.parts.card ≤ 1 := by
    rw [← colLen_zero_ofPartition]; exact colLen_ofPartition_indiscrete_le_one (d * k)
  have key (ν : (d * k).Partition) :
      (plethysmCoeff d k (ofPartition ν) : ℤ) = if ν = ind then 1 else 0 := by
    let n := max 1 ν.parts.card
    have hi : ind.parts.card ≤ Fintype.card (Fin n) := by
      simpa only [Fintype.card_fin] using hind.trans (le_max_left 1 ν.parts.card)
    have hpeq : (⟨hsymmPlethysm (Fin n) ℤ d k,
        hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ d k⟩ :
          symmetricHomogeneousSubmodule (Fin n) ℤ (d * k)) =
        schurPolyBasis (Fin n) ℤ (d * k) ⟨ind, hi⟩ := Subtype.ext <|
      show hsymmPlethysm (Fin n) ℤ d k = (schurPolyBasis (Fin n) ℤ (d * k) ⟨ind, hi⟩ : _) from by
        rw [coe_schurPolyBasis, schurPoly_indiscrete, hh n]
    have hc := intCast_plethysmCoeff_eq_hsymmPlethysmSchurCoeff n d k ⟨ν, le_max_right _ _⟩
    rw [hsymmPlethysmSchurCoeff_def, hpeq, Module.Basis.repr_self, Finsupp.single_apply] at hc
    simpa [Subtype.ext_iff, eq_comm] using hc
  refine ⟨hμ₀' ▸ Nat.cast_injective (R := ℤ) (by simpa using key ind), fun {μ} hμ ↦ ?_⟩
  by_cases hcard : μ.card = d * k
  · have h := key (μ.toPartition hcard)
    rw [ofPartition_toPartition hcard, ite_eq_right fun heq ↦
      hμ (by rw [← ofPartition_toPartition hcard, heq, hμ₀'])] at h
    exact Nat.cast_injective (R := ℤ) h
  · exact plethysmCoeff_eq_zero_of_card_ne hcard

private theorem ofPartition_indiscrete_zero : ofPartition (Nat.Partition.indiscrete 0) = ⊥ :=
  YoungDiagram.ext <| (card_eq_zero.mp (card_ofPartition _)).trans cells_bot.symm

/-- At $d = 0$, the empty diagram has plethysm coefficient `1`. -/
@[simp, grind =]
theorem plethysmCoeff_zero_left_bot (k : ℕ) : plethysmCoeff 0 k ⊥ = 1 :=
  (plethysmCoeff_of_eq_hsymm (zero_mul k) ofPartition_indiscrete_zero fun _ ↦ by simp).1

/-- At $d = 0$, every nonempty diagram has plethysm coefficient `0`. -/
theorem plethysmCoeff_zero_left_of_ne_bot (k : ℕ) {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    plethysmCoeff 0 k μ = 0 :=
  (plethysmCoeff_of_eq_hsymm (zero_mul k) ofPartition_indiscrete_zero fun _ ↦ by simp).2 hμ

/-- At $k = 0$, the empty diagram has plethysm coefficient `1`. -/
@[simp, grind =]
theorem plethysmCoeff_zero_right_bot (d : ℕ) : plethysmCoeff d 0 ⊥ = 1 :=
  (plethysmCoeff_of_eq_hsymm (mul_zero d) ofPartition_indiscrete_zero fun _ ↦ by simp).1

/-- At $k = 0$, every nonempty diagram has plethysm coefficient `0`. -/
theorem plethysmCoeff_zero_right_of_ne_bot (d : ℕ) {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    plethysmCoeff d 0 μ = 0 :=
  (plethysmCoeff_of_eq_hsymm (mul_zero d) ofPartition_indiscrete_zero fun _ ↦ by simp).2 hμ

/-- Whenever $d \cdot k = 0$, the empty diagram has plethysm coefficient `1`. -/
theorem plethysmCoeff_bot_of_mul_eq_zero {d k : ℕ} (h : d * k = 0) : plethysmCoeff d k ⊥ = 1 := by
  rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp

/-- Boundary case $d = 1$: the single-row diagram $(k)$ has plethysm coefficient `1`. -/
@[simp, grind =]
theorem plethysmCoeff_one_left_indiscrete (k : ℕ) :
    plethysmCoeff 1 k (ofPartition (Nat.Partition.indiscrete k)) = 1 :=
  (plethysmCoeff_of_eq_hsymm (one_mul k) rfl fun _ ↦ by simp).1

/-- Boundary case $d = 1$: every diagram other than $(k)$ has coefficient `0`. -/
theorem plethysmCoeff_one_left_of_ne (k : ℕ) {μ : YoungDiagram}
    (hμ : μ ≠ ofPartition (Nat.Partition.indiscrete k)) : plethysmCoeff 1 k μ = 0 :=
  (plethysmCoeff_of_eq_hsymm (one_mul k) rfl fun _ ↦ by simp).2 hμ

/-- Boundary case $k = 1$: the single-row diagram $(d)$ has plethysm coefficient `1`. -/
@[simp, grind =]
theorem plethysmCoeff_one_right_indiscrete (d : ℕ) :
    plethysmCoeff d 1 (ofPartition (Nat.Partition.indiscrete d)) = 1 :=
  (plethysmCoeff_of_eq_hsymm (mul_one d) rfl fun _ ↦ by simp).1

/-- Boundary case $k = 1$: every diagram other than $(d)$ has coefficient `0`. -/
theorem plethysmCoeff_one_right_of_ne (d : ℕ) {μ : YoungDiagram}
    (hμ : μ ≠ ofPartition (Nat.Partition.indiscrete d)) : plethysmCoeff d 1 μ = 0 :=
  (plethysmCoeff_of_eq_hsymm (mul_one d) rfl fun _ ↦ by simp).2 hμ

private theorem plethysmCoeff_two_two_of_rows {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2)
    {r₀ r₁ : ℕ} (h0 : μ.rowLen 0 = r₀) (h1 : μ.rowLen 1 = r₁) :
    (plethysmCoeff 2 2 μ : ℤ) =
      (if r₀ + 1 = 5 ∧ r₁ = 0 then 1 else 0) + (if r₀ + 1 = 3 ∧ r₁ = 2 then 1 else 0) -
        (if r₀ + 1 = 2 ∧ r₁ = 3 then 1 else 0) := by
  let m (x y : ℕ) : MvPolynomial (Fin 2) ℤ := monomial (Finsupp.equivFunOnFinite.symm ![x, y]) 1
  have hm (x y : ℕ) : m x y = X 0 ^ x * X 1 ^ y := by
    dsimp only [m]; rw [monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]; simp
  let f : Fin 3 → MvPolynomial (Fin 2) ℤ := fun i ↦
    if i = 0 then X 1 ^ 2 else if i = 1 then X 0 * X 1 else X 0 ^ 2
  have haeval : hsymmPlethysm (Fin 2) ℤ 2 2 = aeval f (hsymm (Fin 3) ℤ 2) := by
    have hf : (fun s : Sym (Fin 2) 2 ↦ ((s : Multiset (Fin 2)).map (X (R := ℤ))).prod) =
        f ∘ symFinTwoEquiv 2 := funext fun s ↦ by
      rw [show (s : Multiset (Fin 2)) = (((symFinTwoEquiv 2).symm (symFinTwoEquiv 2 s) :
        Sym (Fin 2) 2) : Multiset (Fin 2)) by simp, coe_symFinTwoEquiv_symm_apply]
      change _ = f (symFinTwoEquiv 2 s); generalize symFinTwoEquiv 2 s = j
      fin_cases j <;> simp [f, pow_two]
    rw [hsymmPlethysm_def, hf, ← aeval_rename, rename_hsymm]
  have hgen := congrArg (PowerSeries.coeff 2) (mk_aeval_hsymm_eq_prod_mk_pow (R := ℤ) f)
  simp only [PowerSeries.coeff_mk, Fin.prod_univ_three] at hgen
  simp_rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hgen
  simp only [sum_range_succ, sum_range_zero, PowerSeries.coeff_mk] at hgen
  rw [show f 0 = X 1 ^ 2 from rfl, show f 1 = X 0 * X 1 from rfl,
    show f 2 = X 0 ^ 2 from rfl] at hgen
  have hmul : hsymmPlethysm (Fin 2) ℤ 2 2 *
      alternant (Fin 2) ℤ (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ)) = m 5 0 - m 0 5 + m 3 2 - m 2 3 := by
    rw [haeval, hgen, show alternant (Fin 2) ℤ (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ)) = X 0 - X 1 by
      rw [alternant_def, det_fin_two]; simp, hm 5 0, hm 0 5, hm 3 2, hm 2 3]; ring
  have h := (coeff_hsymmPlethysm_mul_alternant (R := ℤ) 2 2 2 hμ).symm
  have hfun : (fun j : Fin 2 ↦ μ.betaNumber 2 j) = ![r₀ + 1, r₁] := funext fun j ↦ by
    fin_cases j <;> simp [betaNumber_def, h0, h1]
  have hvec (a b : ℕ) : (![r₀ + 1, r₁] : Fin 2 → ℕ) = ![a, b] ↔ r₀ + 1 = a ∧ r₁ = b :=
    ⟨fun heq ↦ ⟨congrFun heq 0, congrFun heq 1⟩, fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩
  rw [hfun, hmul, ← lcoeff_apply (R := ℤ)] at h
  simpa only [m, map_add, map_sub, lcoeff_apply, coeff_monomial,
    Finsupp.equivFunOnFinite.symm.injective.eq_iff, hvec, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, false_and, ↓reduceIte, sub_zero] using h

/-- Concrete positive witness: `(4)` occurs with multiplicity `1` in $h_2[h_2]$. -/
theorem plethysmCoeff_two_two_row_four :
    plethysmCoeff 2 2 (ofRowLens [4] (by decide)) = 1 := by
  let μ := ofRowLens [4] (by decide)
  have hc : μ.colLen 0 = 1 := by rw [← length_rowLens, rowLens_length_ofRowLens (by decide)]; rfl
  exact Nat.cast_injective (R := ℤ) <| by
    simpa using plethysmCoeff_two_two_of_rows (by omega : μ.colLen 0 ≤ 2)
      (rowLen_ofRowLens ⟨0, by simp⟩) (rowLen_eq_zero_iff.mpr (by omega : μ.colLen 0 ≤ 1))

/-- Concrete negative witness (same size `4`, length `2`): `(3, 1)` occurs with multiplicity `0`. -/
theorem plethysmCoeff_two_two_three_one :
    plethysmCoeff 2 2 (ofRowLens [3, 1] (by decide)) = 0 := by
  have hc : (ofRowLens [3, 1] (by decide)).colLen 0 ≤ 2 := by
    rw [← length_rowLens, rowLens_length_ofRowLens (by decide)]; decide
  exact Nat.cast_injective (R := ℤ) <| by
    simpa using plethysmCoeff_two_two_of_rows hc (rowLen_ofRowLens ⟨0, by simp⟩)
      (rowLen_ofRowLens ⟨1, by simp⟩)

/-- Concrete positive witness: `(2, 2)` occurs with multiplicity `1` in $h_2[h_2]$. -/
theorem plethysmCoeff_two_two_two_two :
    plethysmCoeff 2 2 (ofRowLens [2, 2] (by decide)) = 1 := by
  have hc : (ofRowLens [2, 2] (by decide)).colLen 0 ≤ 2 := by
    rw [← length_rowLens, rowLens_length_ofRowLens (by decide)]; decide
  exact Nat.cast_injective (R := ℤ) <| by
    simpa using plethysmCoeff_two_two_of_rows hc (rowLen_ofRowLens ⟨0, by simp⟩)
      (rowLen_ofRowLens ⟨1, by simp⟩)

end SmallCases

end PaperLib.RepresentationTheory.SymmetricGroup
