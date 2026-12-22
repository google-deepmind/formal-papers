module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Immaculate
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Ribbon
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Duality
public import PaperLib.Combinatorics.NoncommSymmetricFunction.QuasisymmetricSeries
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Hopf Algebra Structures on `NSym` and `QSymSeries`, Duality, and Skewing Action

This module equips `NSym R` and `NSym.QSymSeries R` with dual graded bialgebra structures over
any commutative semiring $R$ and graded Hopf algebra structures over any commutative ring $R$,
establishes the pairing `NSym.nsymQSymSeriesPairing` dualizing $\{H_\alpha\}$ to $\{M_\alpha\}$
and $\{R_\alpha\}$ to $\{F_\alpha\}$, proves Takeuchi's antipode formulas on $\{M_\alpha\}$ and
$\{H_\beta\}$, and constructs the skewing action `NSym.perpSeriesOp` under standard Lean axioms.

## References

* Darij Grinberg, *Dual immaculate creation operators and a dendriform algebra structure on the
  quasisymmetric functions*, arXiv:1410.0079 (2014) (source licensed under CC0 1.0).
-/

public section

namespace NSym

open Finset
open scoped TensorProduct

/-! ### 1. Bialgebra and Hopf Algebra Structure on `NSym R` -/

section NSymBialgebra

/-- The comultiplication $\Delta : \mathrm{NSym}(R) \to_R \mathrm{NSym}(R) \otimes_R
\mathrm{NSym}(R)$ sending $H_m \mapsto \sum_{i=0}^m H_i \otimes H_{m-i}$. -/
noncomputable def comulNSym (R : Type*) [CommSemiring R] : NSym R →ₐ[R] NSym R ⊗[R] NSym R :=
  NSym.lift fun m : ℕ+ ↦
    ∑ i ∈ range (m.val + 1), (HGen (i : ℤ) : NSym R) ⊗ₜ[R] HGen ((m.val - i : ℕ) : ℤ)
/-- Definitional expansion of `NSym.comulNSym`. -/
theorem comulNSym_def (R : Type*) [CommSemiring R] :
    comulNSym R = NSym.lift fun m : ℕ+ ↦
      ∑ i ∈ range (m.val + 1), (HGen (i : ℤ) : NSym R) ⊗ₜ[R] HGen ((m.val - i : ℕ) : ℤ) := by rfl

section
variable {R : Type*} [CommSemiring R]
@[simp] theorem comulNSym_HBasis_singleton (m : ℕ+) :
    comulNSym R (HBasis [m]) =
      ∑ i ∈ range (m.val + 1), (HGen (i : ℤ) : NSym R) ⊗ₜ[R] HGen ((m.val - i : ℕ) : ℤ) := by
  rw [comulNSym_def, lift_HBasis, List.map_singleton, List.prod_singleton]
/-- Comultiplication of $H_n$ ($n \in \mathbb{N}$):
$\Delta(H_n) = \sum_{i=0}^n H_i \otimes H_{n-i}$. -/
theorem comulNSym_HGen_nat (n : ℕ) :
    comulNSym R (HGen (n : ℤ)) =
      ∑ i ∈ range (n + 1), (HGen (i : ℤ) : NSym R) ⊗ₜ[R] HGen ((n - i : ℕ) : ℤ) := by
  cases n with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ k => rw [HGen_of_pos (by omega), comulNSym_HBasis_singleton]; simp [Nat.toPNat]
/-- Comultiplication of any integer-indexed generator $H_m$ ($m \in \mathbb{Z}$). -/
theorem comulNSym_HGen (m : ℤ) :
    comulNSym R (HGen m) = if 0 ≤ m then
      ∑ i ∈ range (m.toNat + 1), (HGen (i : ℤ) : NSym R) ⊗ₜ[R] HGen ((m.toNat - i : ℕ) : ℤ)
      else 0 := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm; simp [comulNSym_HGen_nat]
  · rw [HGen_of_neg (not_le.mp hm), map_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
private def finConsDep_bij {α : List ℕ+} (a : ℕ+) :
    ((Fin (a.val + 1)) × (∀ j : Fin α.length, Fin (α[j].val + 1))) ≃
      (∀ j : Fin (a :: α).length, Fin ((a :: α)[j].val + 1)) where
  toFun p := Fin.cases p.1 p.2
  invFun v := (v 0, fun j ↦ v j.succ)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
/-- Tensor expansion of $\Delta(H_\alpha)$ over weak split tuples $0 \le v_j \le \alpha_j$. -/
theorem comulNSym_HBasis (α : List ℕ+) :
    comulNSym R (HBasis α) =
      ∑ v : ∀ j : Fin α.length, Fin (α[j].val + 1),
        (HSeq (fun j ↦ ((v j).val : ℤ)) : NSym R) ⊗ₜ[R]
          HSeq (fun j ↦ ((α[j].val - (v j).val : ℕ) : ℤ)) := by
  induction α with
  | nil =>
      rw [HBasis_nil, map_one, Algebra.TensorProduct.one_def, eq_comm,
        Fintype.sum_eq_single (fun j : Fin [].length ↦ j.elim0)]
      · simp
      · intro v hne; exact absurd (funext fun j ↦ j.elim0) hne
  | cons a α ih =>
      rw [HBasis_cons, map_mul, comulNSym_HBasis_singleton, ← Fin.sum_univ_eq_sum_range, ih,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (finConsDep_bij a) _ _ fun ⟨i, v⟩ ↦ ?_
      have hL : (HGen (i.val : ℤ) : NSym R) * HSeq (fun j ↦ ((v j).val : ℤ)) =
          HSeq fun j ↦ ((Fin.cases (motive := fun j ↦ Fin ((a :: α)[j].val + 1)) i v j).val :
            ℤ) := by
        rw [← HSeq_cons]; congr 1; funext j; exact Fin.cases rfl (fun _ ↦ rfl) j
      have hR : (HGen ((a.val - i.val : ℕ) : ℤ) : NSym R) *
            HSeq (fun j ↦ ((α[j].val - (v j).val : ℕ) : ℤ)) = HSeq fun j ↦ (((a :: α)[j].val -
            (Fin.cases (motive := fun j ↦ Fin ((a :: α)[j].val + 1)) i v j).val : ℕ) : ℤ) := by
        rw [← HSeq_cons]; congr 1; funext j; exact Fin.cases rfl (fun _ ↦ rfl) j
      exact congrArg₂ (· ⊗ₜ[R] ·) hL hR
/-- Comultiplication of a ribbon Schur basis element $R_\alpha$ via its coarsening expansion. -/
theorem comulNSym_RBasis {S : Type*} [CommRing S] (α : List ℕ+) :
    comulNSym S (RBasis α) =
      ∑ β ∈ coarsenings α, ((-1 : S) ^ (α.length - β.length)) • comulNSym S (HBasis β) := by
  rw [RBasis_eq_sum_coarsenings, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul (comulNSym S) _ _

end

/-- The counit $\varepsilon : \mathrm{NSym}(R) \to_R R$ sending positive generators to $0$. -/
noncomputable def counitNSym (R : Type*) [CommSemiring R] : NSym R →ₐ[R] R :=
  NSym.lift fun _ : ℕ+ ↦ (0 : R)
/-- Definitional expansion of `NSym.counitNSym`. -/
theorem counitNSym_def (R : Type*) [CommSemiring R] :
    counitNSym R = NSym.lift fun _ : ℕ+ ↦ (0 : R) := by rfl

section
variable {R : Type*} [CommSemiring R]
@[simp] theorem counitNSym_HBasis (α : List ℕ+) :
    counitNSym R (HBasis α) = if α = [] then 1 else 0 := by
  rw [counitNSym_def, lift_HBasis]; cases α <;> simp
@[simp] theorem counitNSym_HGen (m : ℤ) :
    counitNSym R (HGen m) = if m = 0 then 1 else 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [hm, hm.ne]
  · simp
  · rw [HGen_of_pos hm, counitNSym_HBasis]; simp [hm.ne']
/-- The counit sends $1 \in \mathrm{NSym}(R)$ to $1 \in R$. -/
theorem counitNSym_one : counitNSym R (1 : NSym R) = 1 := map_one _
@[simp] theorem counitNSym_RBasis {S : Type*} [CommRing S] (α : List ℕ+) :
    counitNSym S (RBasis α) = if α = [] then 1 else 0 := by
  cases α with | nil => simp | cons a t =>
    rw [RBasis_eq_sum_coarsenings, map_sum, ite_eq_right_iff.mpr (by simp)]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hne : β ≠ [] := fun h ↦ by
      have hw := compWeight_coarsenComp (a :: t) (mem_coarsenings_iff.mp hβ).choose
      rw [(mem_coarsenings_iff.mp hβ).choose_spec, h, compWeight_nil, compWeight_cons] at hw
      have ha : 0 < a.val := a.pos; omega
    simp [map_smul, counitNSym_HBasis, hne]

end

private lemma comulNSym_coassoc (R : Type*) [CommSemiring R] :
    (Algebra.TensorProduct.assoc R R R (NSym R) (NSym R) (NSym R)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulNSym R) (.id R (NSym R))).comp (comulNSym R)) =
      (Algebra.TensorProduct.map (.id R (NSym R)) (comulNSym R)).comp (comulNSym R) := by
  refine algHom_ext fun m ↦ ?_
  simp only [AlgHom.comp_apply, comulNSym_HBasis_singleton, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, comulNSym_HGen_nat,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  change (∑ i ∈ range (m.val + 1), ∑ j ∈ range (i + 1), (HGen (j : ℤ) : NSym R) ⊗ₜ[R]
      ((HGen ((i - j : ℕ) : ℤ) : NSym R) ⊗ₜ[R] HGen ((m.val - i : ℕ) : ℤ))) =
    ∑ j ∈ range (m.val + 1), ∑ k ∈ range (m.val - j + 1), (HGen (j : ℤ) : NSym R) ⊗ₜ[R]
      ((HGen (k : ℤ) : NSym R) ⊗ₜ[R] HGen ((m.val - j - k : ℕ) : ℤ))
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp; ext <;> simp; omega)
    (fun q _ ↦ by ext <;> simp) fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [show m.val - p.2 - (p.1 - p.2) = m.val - p.1 by omega]
private lemma comulNSym_rTensor_counit (R : Type*) [CommSemiring R] :
    (Algebra.TensorProduct.map (counitNSym R) (.id R (NSym R))).comp (comulNSym R) =
      (Algebra.TensorProduct.lid R (NSym R)).symm := by
  refine algHom_ext fun m ↦ ?_
  simp only [AlgHom.comp_apply, comulNSym_HBasis_singleton, map_sum,
    Algebra.TensorProduct.map_tmul, counitNSym_HGen, Nat.cast_eq_zero, AlgHom.coe_id, id_eq,
    AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_symm_apply]
  rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [hi])
    (fun h ↦ absurd (mem_range.mpr (Nat.succ_pos _)) h)]
  simp [show Nat.toPNat m.val m.pos = m from PNat.eq rfl]
private lemma comulNSym_lTensor_counit (R : Type*) [CommSemiring R] :
    (Algebra.TensorProduct.map (.id R (NSym R)) (counitNSym R)).comp (comulNSym R) =
      (Algebra.TensorProduct.rid R R (NSym R)).symm := by
  refine algHom_ext fun m ↦ ?_
  simp only [AlgHom.comp_apply, comulNSym_HBasis_singleton, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, counitNSym_HGen, Nat.cast_eq_zero,
    AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_symm_apply]
  rw [Finset.sum_eq_single m.val
    (fun i hi _ ↦ by have := Nat.lt_succ_iff.mp (mem_range.mp hi); simp [show m.val - i ≠ 0 by
      omega])
    (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_self _)) h)]
  simp [show Nat.toPNat m.val m.pos = m from PNat.eq rfl]
/-- Coalgebra structure on `NSym R` induced by `NSym.comulNSym` and `NSym.counitNSym`. -/
noncomputable scoped instance instCoalgebraNSym (R : Type*) [CommSemiring R] :
    Coalgebra R (NSym R) where
  comul := (comulNSym R).toLinearMap
  counit := (counitNSym R).toLinearMap
  coassoc := by exact congrArg AlgHom.toLinearMap (comulNSym_coassoc R)
  rTensor_counit_comp_comul := by exact congrArg AlgHom.toLinearMap (comulNSym_rTensor_counit R)
  lTensor_counit_comp_comul := by exact congrArg AlgHom.toLinearMap (comulNSym_lTensor_counit R)
open scoped NSym in
/-- Bialgebra structure on `NSym R` extending `NSym.instCoalgebraNSym`. -/
noncomputable scoped instance instBialgebraNSym (R : Type*) [CommSemiring R] :
    Bialgebra R (NSym R) :=
  Bialgebra.mk' R (NSym R) (by exact map_one (counitNSym R))
    (by intro a b; exact map_mul (counitNSym R) a b) (by exact map_one (comulNSym R))
    (by intro a b; exact map_mul (comulNSym R) a b)
open scoped NSym
/-- Definitional equality for `Coalgebra.comul` on `NSym R`. -/
theorem comul_NSym_def (R : Type*) [CommSemiring R] :
    (Coalgebra.comul : NSym R →ₗ[R] NSym R ⊗[R] NSym R) = (comulNSym R).toLinearMap := by rfl
/-- Evaluation of `Coalgebra.comul` on `NSym R` via `NSym.comulNSym`. -/
theorem comul_NSym_apply (R : Type*) [CommSemiring R] (f : NSym R) :
    Coalgebra.comul (R := R) f = comulNSym R f := by rfl
/-- Definitional equality for `Coalgebra.counit` on `NSym R`. -/
theorem counit_NSym_def (R : Type*) [CommSemiring R] :
    (Coalgebra.counit : NSym R →ₗ[R] R) = (counitNSym R).toLinearMap := by rfl
/-- Evaluation of `Coalgebra.counit` on `NSym R` via `NSym.counitNSym`. -/
theorem counit_NSym_apply (R : Type*) [CommSemiring R] (f : NSym R) :
    Coalgebra.counit (R := R) f = counitNSym R f := by rfl

end NSymBialgebra

section NSymHopfAlgebra
/-- The antipode candidate $S : \mathrm{NSym}(R) \to_R \mathrm{NSym}(R)$ sending
$R_\alpha \mapsto (-1)^{|\alpha|} R_{\omega(\alpha)}$. -/
noncomputable def antipodeNSym (R : Type*) [CommRing R] : NSym R →ₗ[R] NSym R :=
  (basisR R).constr R fun α ↦ (-1 : R) ^ compWeight α • RBasis (compOmega α)
/-- Definitional expansion of `NSym.antipodeNSym`. -/
theorem antipodeNSym_def (R : Type*) [CommRing R] : antipodeNSym R =
    (basisR R).constr R fun α ↦ (-1 : R) ^ compWeight α • RBasis (compOmega α) := by rfl
@[simp] theorem antipodeNSym_RBasis {R : Type*} [CommRing R] (α : List ℕ+) :
    antipodeNSym R (RBasis α) = (-1 : R) ^ compWeight α • RBasis (compOmega α) := by
  rw [antipodeNSym_def, ← basisR_apply (R := R) α, Module.Basis.constr_basis]
@[simp] theorem antipodeNSym_one {R : Type*} [CommRing R] :
    antipodeNSym R (1 : NSym R) = 1 := by
  rw [← RBasis_nil, antipodeNSym_RBasis, compWeight_nil, pow_zero, one_smul, compOmega_nil,
    RBasis_nil]
private lemma antipodeNSym_RBasis_mul {R : Type*} [CommRing R] (α β : List ℕ+) :
    antipodeNSym R (RBasis α * RBasis β) =
      antipodeNSym R (RBasis β) * antipodeNSym R (RBasis α) := by
  by_cases hα : α = []; · subst hα; simp
  by_cases hβ : β = []; · subst hβ; simp
  have hωα : compOmega α ≠ [] := fun h ↦ hα (compWeight_eq_zero_iff.mp
    (by simpa [h] using (compWeight_compOmega α).symm))
  have hωβ : compOmega β ≠ [] := fun h ↦ hβ (compWeight_eq_zero_iff.mp
    (by simpa [h] using (compWeight_compOmega β).symm))
  rw [RBasis_mul hα hβ, map_add, antipodeNSym_RBasis, antipodeNSym_RBasis, antipodeNSym_RBasis,
    antipodeNSym_RBasis, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    RBasis_mul hωβ hωα, smul_add, compOmega_append, compOmega_nearConcat, compWeight_append,
    compWeight_nearConcat, pow_add, mul_comm ((-1 : R) ^ compWeight β), add_comm]
/-- Antimultiplicativity of `NSym.antipodeNSym` on `NSym R`: $S(ab) = S(b) S(a)$. -/
theorem antipodeNSym_mul {R : Type*} [CommRing R] (a b : NSym R) :
    antipodeNSym R (a * b) = antipodeNSym R b * antipodeNSym R a := by
  let L₁ := (LinearMap.mul R (NSym R)).compr₂ (antipodeNSym R)
  let L₂ := (LinearMap.mul R (NSym R)).flip.compl₁₂ (antipodeNSym R) (antipodeNSym R)
  have hEq : L₁ = L₂ := (basisR R).ext fun α ↦ (basisR R).ext fun β ↦ by
    simp only [L₁, L₂, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.flip_apply, basisR_apply]
    exact antipodeNSym_RBasis_mul α β
  exact LinearMap.congr_fun (LinearMap.congr_fun hEq a) b
private lemma adjoin_HBasis_singleton_eq_top {R : Type*} [CommRing R] :
    Algebra.adjoin R (Set.range fun m : ℕ+ ↦ (HBasis [m] : NSym R)) = ⊤ := by
  rw [eq_top_iff]; intro f _; rw [eq_sum_coeffH_smul_HBasis f]
  refine Subalgebra.sum_mem _ fun α _ ↦ Subalgebra.smul_mem _ ?_ _
  clear ‹α ∈ _›; induction α with
  | nil => rw [HBasis_nil]; exact Subalgebra.one_mem _
  | cons a t ih => rw [HBasis_cons]; exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨a, rfl⟩) ih
private lemma nearConcat_replicate_one (i : ℕ) (b : ℕ+) :
    nearConcat (List.replicate (i + 1) 1) [b] = List.replicate i 1 ++ [1 + b] := by
  induction i with | zero => rfl | succ k ih =>
    change 1 :: nearConcat (List.replicate (k + 1) 1) [b] = _; rw [ih]; rfl
private lemma antipodeNSym_HGen_nat {R : Type*} [CommRing R] (n : ℕ) :
    antipodeNSym R (HGen (n : ℤ)) = (-1 : R) ^ n • RBasis (List.replicate n 1) := by
  cases n with | zero => simp | succ k =>
    rw [HGen_of_pos (by omega), show Nat.toPNat ((k + 1 : ℕ) : ℤ).toNat (by omega) =
        k.succPNat from rfl, ← RBasis_singleton, antipodeNSym_RBasis, compOmega_singleton,
      compWeight_singleton]; simp [Nat.succPNat]
private lemma sum_antipode_mul_HGen_gen {R : Type*} [CommRing R] (m : ℕ+) (isLeft : Bool) :
    (∑ i ∈ range (m.val + 1),
      if isLeft then antipodeNSym R (HGen (i : ℤ)) * HGen ((m.val - i : ℕ) : ℤ)
      else (HGen (i : ℤ) : NSym R) * antipodeNSym R (HGen ((m.val - i : ℕ) : ℤ))) = 0 := by
  set n := m.val; have hm0 : 0 < n := m.pos
  let u : ℕ → NSym R
    | 0 => 0
    | i + 1 => if hi : i < n then (-1 : R) ^ i • RBasis (if isLeft then
        List.replicate i 1 ++ [Nat.toPNat (n - i) (by omega)]
        else Nat.toPNat (n - i) (by omega) :: List.replicate i 1) else 0
  have h1 : Nat.toPNat (n - (n - 1)) (by omega) = (1 : ℕ+) :=
    PNat.eq (by change n - (n - 1) = 1; omega)
  have hL : ∀ i ∈ range (n + 1),
      (if isLeft then antipodeNSym R (HGen (i : ℤ)) * HGen ((n - i : ℕ) : ℤ)
        else (HGen ((n - i : ℕ) : ℤ) : NSym R) * antipodeNSym R (HGen (i : ℤ))) =
      u (i + 1) - u i := by
    intro i hi; have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rcases eq_or_lt_of_le hin with rfl | hlt
    · have hun : u n = (-1 : R) ^ (n - 1) • RBasis (List.replicate n 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        simp only [u, show n - 1 < n by omega, ↓reduceDIte, h1]
        cases isLeft <;> simp [← List.replicate_succ, ← List.replicate_succ',
          show n - 1 + 1 = n by omega]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Int.ofNat_zero,
          HGen_zero, one_mul, mul_one, antipodeNSym_HGen_nat, show u (n + 1) = 0 by simp [u], hun,
          zero_sub] <;>
        (conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_neg_one, neg_smul,
          show n - 1 + 1 = n by omega])
    · have hRi : (HGen ((n - i : ℕ) : ℤ) : NSym R) =
          RBasis [Nat.toPNat (n - i) (by omega)] := by
        rw [HGen_of_pos (by omega), RBasis_singleton]; simp [Nat.toPNat]
      cases i with | zero => cases isLeft <;> simp [u, hlt] | succ k =>
        have hklt : k < n := by omega
        have h1b : (1 : ℕ+) + Nat.toPNat (n - (k + 1)) (by omega) =
            Nat.toPNat (n - k) (by omega) := PNat.eq (by change 1 + (n - (k + 1)) = n - k; omega)
        have hb1 : Nat.toPNat (n - (k + 1)) (by omega) + (1 : ℕ+) =
            Nat.toPNat (n - k) (by omega) := PNat.eq (by change (n - (k + 1)) + 1 = n - k; omega)
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte, hRi, antipodeNSym_HGen_nat,
            Algebra.mul_smul_comm]
          rw [RBasis_mul (List.cons_ne_nil _ _) (by simp)]
          simp only [List.singleton_append, List.replicate_succ, nearConcat_singleton_cons, hb1,
            smul_add, u, hlt, hklt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, pow_succ,
            mul_neg_one, neg_smul, sub_eq_add_neg]
        · simp only [↓reduceIte, antipodeNSym_HGen_nat, hRi, Algebra.smul_mul_assoc]
          rw [RBasis_mul (by simp) (List.cons_ne_nil _ _)]
          simp only [nearConcat_replicate_one, h1b, smul_add, u, hlt, hklt, ↓reduceDIte,
            ↓reduceIte, pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg]
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.sum_range_reflect (fun i ↦ (HGen (i : ℤ) : NSym R) *
      antipodeNSym R (HGen ((n - i : ℕ) : ℤ))) (n + 1)]
    have href : (∑ j ∈ range (n + 1), (HGen ((n + 1 - 1 - j : ℕ) : ℤ) : NSym R) *
        antipodeNSym R (HGen ((n - (n + 1 - 1 - j) : ℕ) : ℤ))) =
        ∑ j ∈ range (n + 1), (u (j + 1) - u j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
        simpa only [Bool.false_eq_true, ↓reduceIte] using hL j hj
    rw [href, Finset.sum_range_sub u (n + 1)]; simp [u]
  · simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun i hi ↦ by simpa only [↓reduceIte] using hL i hi,
      Finset.sum_range_sub u (n + 1)]; simp [u]
private noncomputable def antipodeNSymAlgHomOp (R : Type*) [CommRing R] :
    NSym R →ₐ[R] (NSym R)ᵐᵒᵖ where
  toFun a := MulOpposite.op (antipodeNSym R a)
  map_one' := by simp
  map_mul' a b := by simp [antipodeNSym_mul]
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]
private lemma antipodeNSym_conv_left (R : Type*) [CommRing R] :
    WithConv.toConv (antipodeNSym R) * WithConv.toConv LinearMap.id = 1 := by
  have hS : (MulOpposite.opLinearEquiv R (M := NSym R)).symm.toLinearMap ∘ₗ
      (antipodeNSymAlgHomOp R).toLinearMap = antipodeNSym R := by ext a; rfl
  rw [← hS]
  refine HopfAlgebra.convMul_id_eq_one_of_adjoin_eq_top (R := R) (antipodeNSymAlgHomOp R)
    (adjoin_HBasis_singleton_eq_top (R := R)) fun x ⟨m, hm⟩ ↦ ?_
  rw [← hm, comul_NSym_apply, comulNSym_HBasis_singleton, map_sum, map_sum, counit_NSym_apply,
    counitNSym_HBasis]
  simp only [LinearMap.rTensor_tmul, List.cons_ne_nil, ↓reduceIte, map_zero, LinearMap.mul'_apply]
  simp_rw [LinearMap.congr_fun hS]
  simpa only [↓reduceIte] using sum_antipode_mul_HGen_gen (R := R) m true
private lemma antipodeNSym_conv_right (R : Type*) [CommRing R] :
    WithConv.toConv LinearMap.id * WithConv.toConv (antipodeNSym R) = 1 := by
  have hS : (MulOpposite.opLinearEquiv R (M := NSym R)).symm.toLinearMap ∘ₗ
      (antipodeNSymAlgHomOp R).toLinearMap = antipodeNSym R := by ext a; rfl
  rw [← hS]
  refine HopfAlgebra.id_convMul_eq_one_of_adjoin_eq_top (R := R) (antipodeNSymAlgHomOp R)
    (adjoin_HBasis_singleton_eq_top (R := R)) fun x ⟨m, hm⟩ ↦ ?_
  rw [← hm, comul_NSym_apply, comulNSym_HBasis_singleton, map_sum, map_sum, counit_NSym_apply,
    counitNSym_HBasis]
  simp only [LinearMap.lTensor_tmul, List.cons_ne_nil, ↓reduceIte, map_zero, LinearMap.mul'_apply]
  simp_rw [LinearMap.congr_fun hS]
  simpa only [Bool.false_eq_true, ↓reduceIte] using sum_antipode_mul_HGen_gen (R := R) m false
/-- Hopf algebra structure on `NSym R` over any commutative ring $R$. -/
noncomputable scoped instance instHopfAlgebraNSym (R : Type*) [CommRing R] :
    HopfAlgebra R (NSym R) :=
  HopfAlgebra.ofConvInverse (antipodeNSym R)
    (by exact antipodeNSym_conv_left R) (by exact antipodeNSym_conv_right R)
open scoped NSym
/-- Definitional equality for `HopfAlgebra.antipode` on `NSym R`. -/
theorem antipode_NSym_def (R : Type*) [CommRing R] :
    (HopfAlgebra.antipode R : NSym R →ₗ[R] NSym R) = antipodeNSym R := by rfl
/-- Evaluation of `HopfAlgebra.antipode` on `NSym R` via `NSym.antipodeNSym`. -/
theorem antipode_NSym_apply (R : Type*) [CommRing R] (f : NSym R) :
    HopfAlgebra.antipode R f = antipodeNSym R f := by rfl
@[simp] theorem antipode_NSym_RBasis {R : Type*} [CommRing R] (α : List ℕ+) :
    HopfAlgebra.antipode R (RBasis α : NSym R) =
      (-1 : R) ^ compWeight α • RBasis (compOmega α) :=
  antipodeNSym_RBasis α
private lemma coarsenings_replicate_one (n : ℕ) :
    coarsenings (List.replicate n 1) = compsOfWeight n := by
  have hw : compWeight (List.replicate n 1) = n := by
    rw [compWeight_def, List.map_replicate, PNat.val_ofNat, List.sum_replicate, smul_eq_mul,
      mul_one]
  have hd : compPartialSums (List.replicate n 1) = Ico 1 n := by
    ext k; rw [compPartialSums_def, mem_image, mem_Ico]
    refine ⟨fun ⟨i, hi, hik⟩ ↦ ?_, fun ⟨hk1, hkn⟩ ↦ ⟨k, mem_Ico.mpr ⟨hk1, by simp [hkn]⟩, ?_⟩⟩
    · rw [mem_Ico, List.length_replicate] at hi
      rw [← hik, List.take_replicate, min_eq_left hi.2.le, compWeight_def, List.map_replicate,
        PNat.val_ofNat, List.sum_replicate, smul_eq_mul, mul_one]; exact hi
    · rw [List.take_replicate, min_eq_left hkn.le, compWeight_def, List.map_replicate,
        PNat.val_ofNat, List.sum_replicate, smul_eq_mul, mul_one]
  ext δ; rw [mem_coarsenings_iff, mem_compsOfWeight_iff, compPartialSums_coarsens_iff, hd, hw]
  exact ⟨fun ⟨h, _⟩ ↦ h.symm, fun h ↦ ⟨h.symm, h ▸ compPartialSums_subset_Ico δ⟩⟩
/-- Expansion of $S(H_n)$ in the complete homogeneous basis:
$S(H_n) = \sum_{\delta \vDash n} (-1)^{\ell(\delta)} H_\delta$. -/
theorem antipode_NSym_HGen_eq_sum {R : Type*} [CommRing R] (n : ℕ) :
    HopfAlgebra.antipode R (HGen (n : ℤ) : NSym R) =
      ∑ δ ∈ compsOfWeight n, (-1 : R) ^ δ.length • HBasis δ := by
  rw [antipode_NSym_apply, antipodeNSym_HGen_nat, RBasis_eq_sum_coarsenings,
    coarsenings_replicate_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_; rw [smul_smul]
  have hlen : δ.length ≤ n := (mem_compsOfWeight_iff.mp hδ) ▸ length_le_compWeight δ
  have hexp : (-1 : R) ^ n * (-1 : R) ^ (n - δ.length) = (-1 : R) ^ δ.length := by
    rw [← pow_add, show n + (n - δ.length) = 2 * (n - δ.length) + δ.length by omega, pow_add,
      pow_mul]; norm_num
  rw [List.length_replicate, hexp]

end NSymHopfAlgebra

/-! ### 2. Series Pairing, Dual Bases, and Hopf Algebra Structure on `QSymSeries R` -/

section SeriesPairing
/-- Canonical multi-index $x_1^{\alpha_1} x_2^{\alpha_2} \cdots x_\ell^{\alpha_\ell}$ of
Parikh composition $\alpha$. -/
noncomputable def canonMonomial (α : List ℕ+) : ℕ+ →₀ ℕ :=
  ∑ k : Fin α.length, Finsupp.single k.val.succPNat α[k.val].val
/-- Definitional expansion of `NSym.canonMonomial`. -/
theorem canonMonomial_def (α : List ℕ+) :
    canonMonomial α = ∑ k : Fin α.length, Finsupp.single k.val.succPNat α[k.val].val := by rfl
private def succPNatOrderEmb (n : ℕ) : Fin n ↪o ℕ+ where
  toFun k := k.val.succPNat
  inj' _ _ h := Fin.ext (Nat.succ.inj (congrArg PNat.val h))
  map_rel_iff' := fun {a b} ↦ by change a.val + 1 ≤ b.val + 1 ↔ a ≤ b; omega
/-- The Parikh composition of `NSym.canonMonomial α` is `α`. -/
@[simp] theorem parikhComp_canonMonomial (α : List ℕ+) : parikhComp (canonMonomial α) = α := by
  rw [canonMonomial_def]; exact parikhComp_sum_single (succPNatOrderEmb α.length)

/-- The canonical $R$-bilinear pairing
$\langle \cdot, \cdot \rangle : \mathrm{NSym}(R) \times \mathrm{QSymSeries}(R) \to R$
obtained by transferring `NSym.nsymQSymPairing` across `NSym.qsymEquivSeries`. -/
noncomputable def nsymQSymSeriesPairing (R : Type*) [CommSemiring R] :
    NSym R →ₗ[R] QSymSeries R →ₗ[R] R :=
  nsymQSymPairing.compl₂ (qsymEquivSeries R).symm.toLinearMap

/-- Definitional expansion of `NSym.nsymQSymSeriesPairing`. -/
theorem nsymQSymSeriesPairing_def (R : Type*) [CommSemiring R] :
    nsymQSymSeriesPairing R = nsymQSymPairing.compl₂ (qsymEquivSeries R).symm.toLinearMap := by
  rfl

section
variable {R : Type*} [CommSemiring R]
/-- Evaluation of `NSym.nsymQSymSeriesPairing` via `NSym.nsymQSymPairing`. -/
theorem nsymQSymSeriesPairing_apply (a : NSym R) (g : QSymSeries R) :
    nsymQSymSeriesPairing R a g = nsymQSymPairing a ((qsymEquivSeries R).symm g) := by rfl
/-- Any monomial coefficient $[x^m]g$ of $g \in \mathrm{QSymSeries}(R)$ equals
$\langle H_{\pi(m)}, g \rangle$. -/
theorem coeff_eq_nsymQSymSeriesPairing_HBasis (g : QSymSeries R) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff (R := R) m (g : MvPowerSeries ℕ+ R) =
      nsymQSymSeriesPairing R (HBasis (parikhComp m)) g := by
  have hc : g = ∑ α ∈ ((qsymEquivSeries R).symm g).support,
      ((qsymEquivSeries R).symm g) α • qsymMonomial R α := by
    have hg1 : g = qsymEquivSeries R ((qsymEquivSeries R).symm g) :=
      ((qsymEquivSeries R).apply_symm_apply g).symm
    conv_lhs => rw [hg1, eq_sum_coeffM_smul_monomialQSym ((qsymEquivSeries R).symm g), map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [map_smul, qsymEquivSeries_monomialQSym, coeffM_def]
  conv_lhs => rw [hc]
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  simp_rw [Subalgebra.coe_smul, map_smul, coeff_qsymMonomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [nsymQSymSeriesPairing_apply, nsymQSymPairing_HBasis_apply, coeffM_def, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hm).symm
/-- Pairing $H_\alpha$ against $g \in \mathrm{QSymSeries}(R)$ extracts the canonical monomial
coefficient $[x^{\mathrm{canon}(\alpha)}] g$. -/
@[simp] theorem nsymQSymSeriesPairing_HBasis_apply (α : List ℕ+) (g : QSymSeries R) :
    nsymQSymSeriesPairing R (HBasis α) g =
      MvPowerSeries.coeff (R := R) (canonMonomial α) (g : MvPowerSeries ℕ+ R) := by
  rw [coeff_eq_nsymQSymSeriesPairing_HBasis, parikhComp_canonMonomial]
/-- On basis elements, $\langle H_\alpha, M_\beta \rangle = \delta_{\alpha, \beta}$. -/
theorem nsymQSymSeriesPairing_HBasis_qsymMonomial (α β : List ℕ+) :
    nsymQSymSeriesPairing R (HBasis α) (qsymMonomial R β) = if α = β then 1 else 0 := by
  rw [nsymQSymSeriesPairing_HBasis_apply, coeff_qsymMonomial, parikhComp_canonMonomial]
/-- Pairing $f \in \mathrm{NSym}(R)$ against $M_\alpha$ extracts $[H_\alpha]f$. -/
theorem nsymQSymSeriesPairing_apply_qsymMonomial (f : NSym R) (α : List ℕ+) :
    nsymQSymSeriesPairing R f (qsymMonomial R α) = coeffH α f := by
  rw [nsymQSymSeriesPairing_apply, qsymEquivSeries_symm_qsymMonomial,
    nsymQSymPairing_apply_monomialQSym]
/-- Pairing $H_\alpha$ against $F_\beta$ detects refinement:
$\langle H_\alpha, F_\beta \rangle = \mathbf{1}_{\alpha \preceq \beta}$. -/
theorem nsymQSymSeriesPairing_HBasis_fundamentalQSymSeries (α β : List ℕ+)
    [Decidable (Coarsens α β)] :
    nsymQSymSeriesPairing R (HBasis α) (fundamentalQSymSeries R β) =
      if Coarsens α β then 1 else 0 := by
  rw [nsymQSymSeriesPairing_HBasis_apply, coeff_fundamentalQSymSeries,
    ← compWeight_parikhComp (canonMonomial α), parikhComp_canonMonomial]
  exact if_congr compPartialSums_coarsens_iff.symm rfl rfl
/-- Duality of $\{R_\alpha\}$ and $\{F_\beta\}$ under `NSym.nsymQSymSeriesPairing`:
$\langle R_\alpha, F_\beta \rangle = \delta_{\alpha, \beta}$. -/
@[simp] theorem nsymQSymSeriesPairing_RBasis_fundamentalQSymSeries {S : Type*} [CommRing S]
    (α β : List ℕ+) :
    nsymQSymSeriesPairing S (RBasis α) (fundamentalQSymSeries S β) = if α = β then 1 else 0 := by
  classical
  have h1 := congrArg (fun x ↦ (basisR S).repr x β) (RBasis_eq_sum_coarsenings (R := S) α)
  rw [← basisR_apply (R := S) α, Module.Basis.repr_self, Finsupp.single_apply, map_sum,
    sum_apply] at h1
  rw [RBasis_eq_sum_coarsenings, map_sum, LinearMap.sum_apply,
    show (if α = β then (1 : S) else 0) = if β = α then 1 else 0 from if_congr eq_comm rfl rfl,
    h1]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
    nsymQSymSeriesPairing_HBasis_fundamentalQSymSeries, HBasis_eq_sum_coarsenings_RBasis, map_sum,
    sum_apply]
  congr 1; simp_rw [← basisR_apply (R := S), Module.Basis.repr_self, Finsupp.single_apply,
    Finset.sum_ite_eq, mem_coarsenings_iff]
/-- Left nondegeneracy of `NSym.nsymQSymSeriesPairing`. -/
theorem ext_pairing_series_left {a₁ a₂ : NSym R}
    (h : ∀ g : QSymSeries R, nsymQSymSeriesPairing R a₁ g = nsymQSymSeriesPairing R a₂ g) :
    a₁ = a₂ :=
  ext_pairing_left fun g ↦ by
    simpa only [nsymQSymSeriesPairing_apply, LinearEquiv.symm_apply_apply] using
      h (qsymEquivSeries R g)
/-- Right nondegeneracy of `NSym.nsymQSymSeriesPairing`. -/
theorem ext_pairing_series_right {g₁ g₂ : QSymSeries R}
    (h : ∀ a : NSym R, nsymQSymSeriesPairing R a g₁ = nsymQSymSeriesPairing R a g₂) : g₁ = g₂ :=
  (qsymEquivSeries R).symm.injective <| ext_pairing_right fun a ↦ by
    simpa only [nsymQSymSeriesPairing_apply] using h a

end

end SeriesPairing

section QSymSeriesBialgebra
/-- The comultiplication $\Delta : \mathrm{QSymSeries}(R) \to_R \mathrm{QSymSeries}(R) \otimes_R
\mathrm{QSymSeries}(R)$ defined by deconcatenation on monomial basis elements. -/
noncomputable def comulQSymSeries (R : Type*) [CommSemiring R] :
    QSymSeries R →ₗ[R] QSymSeries R ⊗[R] QSymSeries R :=
  (basisQSymMonomial R).constr R fun α ↦
    ∑ i : Fin (α.length + 1), qsymMonomial R (α.take i.val) ⊗ₜ[R] qsymMonomial R (α.drop i.val)
/-- Definitional expansion of `NSym.comulQSymSeries`. -/
theorem comulQSymSeries_def (R : Type*) [CommSemiring R] :
    comulQSymSeries R = (basisQSymMonomial R).constr R fun α ↦
      ∑ i : Fin (α.length + 1),
        qsymMonomial R (α.take i.val) ⊗ₜ[R] qsymMonomial R (α.drop i.val) := by rfl
/-- The counit $\varepsilon : \mathrm{QSymSeries}(R) \to_R R$ extracting the constant term. -/
noncomputable def counitQSymSeries (R : Type*) [CommSemiring R] : QSymSeries R →ₗ[R] R where
  toFun f := MvPowerSeries.constantCoeff (f : MvPowerSeries ℕ+ R)
  map_add' f g := by simp
  map_smul' c f := by simp
/-- Definitional expansion of `NSym.counitQSymSeries`. -/
theorem counitQSymSeries_def (R : Type*) [CommSemiring R] :
    counitQSymSeries R =
      { toFun := fun f : QSymSeries R ↦ MvPowerSeries.constantCoeff (f : MvPowerSeries ℕ+ R)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp } := by rfl
@[simp] theorem comulQSymSeries_qsymMonomial {R : Type*} [CommSemiring R] (α : List ℕ+) :
    comulQSymSeries R (qsymMonomial R α) = ∑ i : Fin (α.length + 1),
      qsymMonomial R (α.take i.val) ⊗ₜ[R] qsymMonomial R (α.drop i.val) := by
  rw [comulQSymSeries_def, ← basisQSymMonomial_apply R α, Module.Basis.constr_basis]
/-- Evaluation of `NSym.counitQSymSeries`. -/
theorem counitQSymSeries_apply {R : Type*} [CommSemiring R] (f : QSymSeries R) :
    counitQSymSeries R f = MvPowerSeries.constantCoeff (f : MvPowerSeries ℕ+ R) := by rfl
@[simp] theorem counitQSymSeries_qsymMonomial {R : Type*} [CommSemiring R] (α : List ℕ+) :
    counitQSymSeries R (qsymMonomial R α) = if α = [] then 1 else 0 := by
  rw [counitQSymSeries_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_qsymMonomial, parikhComp_zero]
  exact if_congr eq_comm rfl rfl
@[simp] theorem counitQSymSeries_fundamentalQSymSeries {R : Type*} [CommSemiring R]
    (α : List ℕ+) :
    counitQSymSeries R (fundamentalQSymSeries R α) = if α = [] then 1 else 0 := by
  rw [counitQSymSeries_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_fundamentalQSymSeries, map_zero, parikhComp_zero, compPartialSums_nil]
  refine if_congr ⟨fun ⟨h, _⟩ ↦ compWeight_eq_zero_iff.mp h.symm, fun h ↦ ?_⟩ rfl rfl
  subst h; simp
private lemma comulQSymSeries_rTensor_counit {R : Type*} [CommSemiring R] :
    (counitQSymSeries R).rTensor (QSymSeries R) ∘ₗ comulQSymSeries R =
      TensorProduct.mk R R (QSymSeries R) 1 := by
  refine (basisQSymMonomial R).ext fun α ↦ ?_
  simp only [LinearMap.comp_apply, basisQSymMonomial_apply, comulQSymSeries_qsymMonomial, map_sum,
    LinearMap.rTensor_tmul, counitQSymSeries_qsymMonomial, TensorProduct.mk_apply]
  refine (Fintype.sum_eq_single (0 : Fin (α.length + 1)) fun i hi ↦ ?_).trans (by simp)
  have hne : α.take i.val ≠ [] := fun h ↦ hi <| Fin.ext <| by
    have hlen := congrArg List.length h
    rw [List.length_take, List.length_nil, min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at hlen
    exact hlen
  simp [hne]
private lemma comulQSymSeries_lTensor_counit {R : Type*} [CommSemiring R] :
    (counitQSymSeries R).lTensor (QSymSeries R) ∘ₗ comulQSymSeries R =
      (TensorProduct.mk R (QSymSeries R) R).flip 1 := by
  refine (basisQSymMonomial R).ext fun α ↦ ?_
  simp only [LinearMap.comp_apply, basisQSymMonomial_apply, comulQSymSeries_qsymMonomial, map_sum,
    LinearMap.lTensor_tmul, counitQSymSeries_qsymMonomial, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  refine (Fintype.sum_eq_single (Fin.last α.length) fun i hi ↦ ?_).trans (by simp)
  have hne : α.drop i.val ≠ [] := fun h ↦ hi <| Fin.ext <| by
    have hlen := congrArg List.length h
    rw [List.length_drop, List.length_nil] at hlen
    have hil : i.val ≤ α.length := Nat.lt_succ_iff.mp i.isLt
    change i.val = α.length; omega
  simp [hne]
private lemma comulQSymSeries_coassoc {R : Type*} [CommSemiring R] :
    TensorProduct.assoc R (QSymSeries R) (QSymSeries R) (QSymSeries R) ∘ₗ
        (comulQSymSeries R).rTensor (QSymSeries R) ∘ₗ comulQSymSeries R =
      (comulQSymSeries R).lTensor (QSymSeries R) ∘ₗ comulQSymSeries R := by
  refine (basisQSymMonomial R).ext fun α ↦ ?_
  simp only [LinearMap.comp_apply, basisQSymMonomial_apply, comulQSymSeries_qsymMonomial, map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]
  change (∑ i : Fin (α.length + 1), ∑ j : Fin ((α.take i.val).length + 1),
      qsymMonomial R ((α.take i.val).take j.val) ⊗ₜ[R]
        (qsymMonomial R ((α.take i.val).drop j.val) ⊗ₜ[R] qsymMonomial R (α.drop i.val))) =
    ∑ j : Fin (α.length + 1), ∑ k : Fin ((α.drop j.val).length + 1),
      qsymMonomial R (α.take j.val) ⊗ₜ[R]
        (qsymMonomial R ((α.drop j.val).take k.val) ⊗ₜ[R] qsymMonomial R
            ((α.drop j.val).drop k.val))
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun (p : Σ i : Fin (α.length + 1), Fin ((α.take i.val).length + 1)) _ ↦
      (⟨⟨p.2.val, by have := p.1.isLt; have := p.2.isLt; simp at *; omega⟩,
        ⟨p.1.val - p.2.val, by have := p.1.isLt; have := p.2.isLt; simp at *; omega⟩⟩ :
        Σ j : Fin (α.length + 1), Fin ((α.drop j.val).length + 1)))
    (fun (q : Σ j : Fin (α.length + 1), Fin ((α.drop j.val).length + 1)) _ ↦
      (⟨⟨q.1.val + q.2.val, by
          have := q.1.isLt; have := q.2.isLt; simp [List.length_drop] at *; omega⟩,
        ⟨q.1.val, by simp; omega⟩⟩ :
        Σ i : Fin (α.length + 1), Fin ((α.take i.val).length + 1)))
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun p _ ↦ by
      have hp : p.2.val ≤ p.1.val := by have := p.2.isLt; simp at this; omega
      have h1 : p.2.val + (p.1.val - p.2.val) = p.1.val := by omega
      refine Sigma.ext (Fin.ext (by simp [h1])) ?_
      rw [Fin.heq_ext_iff (by simp [h1])])
    (fun q _ ↦ by ext <;> simp)
    fun p _ ↦ by
      have hp : p.2.val ≤ p.1.val := by have := p.2.isLt; simp at this; omega
      rw [List.take_take, min_eq_left hp, List.drop_take, List.drop_drop,
        show p.2.val + (p.1.val - p.2.val) = p.1.val by omega]
/-- Coalgebra structure on `QSymSeries R` induced by `NSym.comulQSymSeries` and
`NSym.counitQSymSeries`. -/
noncomputable instance instCoalgebraQSymSeries (R : Type*) [CommSemiring R] :
    Coalgebra R (QSymSeries R) where
  comul := comulQSymSeries R
  counit := counitQSymSeries R
  coassoc := by exact comulQSymSeries_coassoc
  rTensor_counit_comp_comul := by exact comulQSymSeries_rTensor_counit
  lTensor_counit_comp_comul := by exact comulQSymSeries_lTensor_counit
/-- Definitional equality for `Coalgebra.comul` on `QSymSeries R`. -/
theorem comul_QSymSeries_def (R : Type*) [CommSemiring R] :
    (Coalgebra.comul : QSymSeries R →ₗ[R] QSymSeries R ⊗[R] QSymSeries R) =
      comulQSymSeries R := by rfl
/-- Evaluation of `Coalgebra.comul` on `QSymSeries R` via `NSym.comulQSymSeries`. -/
theorem comul_QSymSeries_apply (R : Type*) [CommSemiring R] (f : QSymSeries R) :
    Coalgebra.comul (R := R) f = comulQSymSeries R f := by rfl
/-- Definitional equality for `Coalgebra.counit` on `QSymSeries R`. -/
theorem counit_QSymSeries_def (R : Type*) [CommSemiring R] :
    (Coalgebra.counit : QSymSeries R →ₗ[R] R) = counitQSymSeries R := by rfl
/-- Evaluation of `Coalgebra.counit` on `QSymSeries R` via `NSym.counitQSymSeries`. -/
theorem counit_QSymSeries_apply (R : Type*) [CommSemiring R] (f : QSymSeries R) :
    Coalgebra.counit (R := R) f = counitQSymSeries R f := by rfl
/-- Pairing $1 \in \mathrm{NSym}(R)$ against $f \in \mathrm{QSymSeries}(R)$ gives
$\varepsilon(f)$. -/
theorem nsymQSymSeriesPairing_one_left {R : Type*} [CommSemiring R] (f : QSymSeries R) :
    nsymQSymSeriesPairing R 1 f = Coalgebra.counit (R := R) f := by
  rw [← HBasis_nil, nsymQSymSeriesPairing_HBasis_apply, canonMonomial_def]
  simp [counit_QSymSeries_apply, counitQSymSeries_apply,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
/-- Pairing $a \in \mathrm{NSym}(R)$ against $1 \in \mathrm{QSymSeries}(R)$ gives
$\varepsilon(a)$. -/
theorem nsymQSymSeriesPairing_one_right {R : Type*} [CommSemiring R] (a : NSym R) :
    nsymQSymSeriesPairing R a 1 = Coalgebra.counit (R := R) a := by
  rw [← qsymMonomial_nil R, nsymQSymSeriesPairing_apply_qsymMonomial, eq_sum_coeffH_smul_HBasis a,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [map_smul, map_smul, coeffH_HBasis, counit_NSym_apply, counitNSym_HBasis, eq_comm]
/-- Dual pairing compatibility for multiplication in `NSym R` and comultiplication in
`QSymSeries R` (Sweedler representation form):
$\langle ab, f \rangle = \sum_{(f)} \langle a, f_{(1)} \rangle \langle b, f_{(2)} \rangle$. -/
theorem nsymQSymSeriesPairing_mul_left_repr {R : Type*} [CommSemiring R] {ι : Type*}
    (a b : NSym R) {f : QSymSeries R} (repr : Coalgebra.Repr R f ι) :
    nsymQSymSeriesPairing R (a * b) f =
      ∑ i ∈ repr.index, nsymQSymSeriesPairing R a (repr.left i) *
        nsymQSymSeriesPairing R b (repr.right i) := by
  have hcomul : ∀ g : QSymSeries R, nsymQSymSeriesPairing R (a * b) g =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (nsymQSymSeriesPairing R a)
        (nsymQSymSeriesPairing R b)) (Coalgebra.comul (R := R) g) := by
    suffices h : (nsymQSymSeriesPairing R (a * b) : QSymSeries R →ₗ[R] R) =
        TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (nsymQSymSeriesPairing R a)
          (nsymQSymSeriesPairing R b)) ∘ₗ Coalgebra.comul from fun g ↦ LinearMap.congr_fun h g
    refine (basisQSymMonomial R).ext fun γ ↦ ?_
    simp only [LinearMap.comp_apply, basisQSymMonomial_apply, comul_QSymSeries_apply,
      comulQSymSeries_qsymMonomial, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply']
    let M₁ : NSym R →ₗ[R] NSym R →ₗ[R] R :=
      LinearMap.mk₂ R (fun x y ↦ nsymQSymSeriesPairing R (x * y) (qsymMonomial R γ))
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp)
    let M₂ : NSym R →ₗ[R] NSym R →ₗ[R] R :=
      LinearMap.mk₂ R (fun x y ↦ ∑ i : Fin (γ.length + 1),
        nsymQSymSeriesPairing R x (qsymMonomial R (γ.take i.val)) *
        nsymQSymSeriesPairing R y (qsymMonomial R (γ.drop i.val)))
        (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
        (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
        (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_left_comm])
    have hM : M₁ = M₂ := (basisH R).ext fun α ↦ (basisH R).ext fun β ↦ by
      simp only [M₁, M₂, LinearMap.mk₂_apply, basisH_apply, HBasis_mul,
        nsymQSymSeriesPairing_HBasis_qsymMonomial]
      by_cases h : α ++ β = γ
      · rw [ite_eq_left_iff.mpr fun e ↦ absurd h e,
          Fintype.sum_eq_single ⟨α.length, Nat.lt_succ_of_le (by rw [← h]; simp)⟩]
        · simp [← h]
        · intro i hne; by_cases h1 : α = γ.take i.val
          · exfalso; apply hne; ext; have hl := congrArg List.length h1
            rw [List.length_take, min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at hl; exact hl.symm
          · simp [h1]
      · rw [ite_eq_right_iff.mpr fun e ↦ absurd e h]; symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases h1 : α = γ.take i.val
        · simp [show β ≠ γ.drop i.val from fun e ↦ h (by rw [h1, e, List.take_append_drop])]
        · simp [h1]
    exact LinearMap.congr_fun (LinearMap.congr_fun hM a) b
  rw [hcomul f, ← repr.eq, map_sum]; rfl
/-- Dual pairing compatibility for multiplication in `NSym R` and comultiplication in
`QSymSeries R`. -/
theorem nsymQSymSeriesPairing_mul_left {R : Type*} [CommSemiring R] (a b : NSym R)
    (f : QSymSeries R) :
    nsymQSymSeriesPairing R (a * b) f =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (nsymQSymSeriesPairing R a)
        (nsymQSymSeriesPairing R b)) (Coalgebra.comul (R := R) f) := by
  rw [nsymQSymSeriesPairing_mul_left_repr a b (Coalgebra.Repr.arbitrary R f),
    ← (Coalgebra.Repr.arbitrary R f).eq, map_sum]; rfl
private noncomputable def vecMonomial {n : ℕ} (w : Fin n → ℕ) : ℕ+ →₀ ℕ :=
  ∑ k : Fin n, Finsupp.single k.val.succPNat (w k)
private lemma vecMonomial_apply {n : ℕ} (w : Fin n → ℕ) (x : ℕ+) :
    vecMonomial w x = if h : x.val - 1 < n then w ⟨x.val - 1, h⟩ else 0 := by
  have hxpos := x.pos; rw [vecMonomial, sum_apply]; split_ifs with hx
  · rw [Finset.sum_eq_single ⟨x.val - 1, hx⟩]
    · rw [show (⟨x.val - 1, hx⟩ : Fin n).val.succPNat = x from
        PNat.eq (by change (x.val - 1) + 1 = x.val; omega), Finsupp.single_eq_same]
    · intro k _ hne; refine Finsupp.single_eq_of_ne fun h ↦ hne (Fin.ext ?_)
      have hv : x.val = k.val + 1 := congrArg PNat.val h; change k.val = x.val - 1; omega
    · intro h; exact absurd (mem_univ _) h
  · refine Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun h ↦ hx ?_
    have hv : x.val = k.val + 1 := congrArg PNat.val h; have hk := k.isLt; omega
private lemma parikhComp_vecMonomial :
    ∀ {n : ℕ} (w : Fin n → ℕ), parikhComp (vecMonomial w) = flattenIntSeq fun k ↦ (w k : ℤ)
  | 0, w => by simp [vecMonomial]
  | n + 1, w => by
      let sh : ℕ+ ↪o ℕ+ := OrderEmbedding.ofStrictMono (· + 1) fun _ _ h ↦ by simpa using h
      let m₂ := vecMonomial fun k : Fin n ↦ w k.succ
      have hm₂ : (∑ k : Fin n, Finsupp.single (k.val + 1).succPNat (w k.succ)) =
          Finsupp.embDomain sh.toEmbedding m₂ := by
        dsimp only [m₂, vecMonomial]; rw [← Finsupp.embDomain.addMonoidHom_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finsupp.embDomain.addMonoidHom_apply, Finsupp.embDomain_single]
        exact congrArg (Finsupp.single · (w k.succ)) (PNat.eq rfl)
      have hvec : vecMonomial w =
          Finsupp.single 1 (w 0) + Finsupp.embDomain sh.toEmbedding m₂ := by
        change ∑ k : Fin (n + 1), Finsupp.single k.val.succPNat (w k) = _
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, hm₂]; rfl
      have hcons : flattenIntSeq (fun k ↦ (w k : ℤ)) =
          flattenIntSeq (Fin.cons (w 0 : ℤ) fun k ↦ (w k.succ : ℤ)) := by
        congr 1; funext k; exact Fin.cases rfl (fun _ ↦ rfl) k
      have ih := parikhComp_vecMonomial fun k : Fin n ↦ w k.succ; rw [hvec, hcons]
      set α := flattenIntSeq fun k : Fin n ↦ (w k.succ : ℤ)
      obtain ⟨f, hf⟩ := (parikhComp_eq_iff m₂ α).mp ih
      have hem : Finsupp.embDomain sh.toEmbedding m₂ =
          ∑ r : Fin α.length, Finsupp.single (f r + 1) α[r.val].val := by
        rw [hf, ← Finsupp.embDomain.addMonoidHom_apply, map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [Finsupp.embDomain.addMonoidHom_apply, Finsupp.embDomain_single]; rfl
      rw [hem]; by_cases hw0 : w 0 = 0
      · rw [hw0, Finsupp.single_zero, zero_add, Int.ofNat_zero, flattenIntSeq_cons_nonpos le_rfl]
        exact parikhComp_sum_single (RelEmbedding.trans f sh)
      · have hw0pos : 0 < w 0 := Nat.pos_of_ne_zero hw0
        have ha : (Nat.toPNat (w 0 : ℤ).toNat (by omega)).val = w 0 := by simp [Nat.toPNat]
        rw [flattenIntSeq_cons_pos (Int.natCast_pos.mpr hw0pos), parikhComp_eq_iff]
        let a₀ := Nat.toPNat (w 0 : ℤ).toNat (by omega)
        let g : Fin (a₀ :: α).length ↪o ℕ+ :=
          OrderEmbedding.ofStrictMono (Fin.cases (1 : ℕ+) fun r ↦ f r + 1) fun a b hab ↦ by
            cases a using Fin.cases with
            | zero => cases b using Fin.cases with
              | zero => exact absurd hab (lt_irrefl _)
              | succ r => exact Subtype.coe_lt_coe.mp (by
                  change 1 < (f r).val + 1; have := (f r).pos; omega)
            | succ r => cases b using Fin.cases with
              | zero => exact absurd hab (Nat.not_lt_zero _)
              | succ s =>
                  have hrs : (f r).val < (f s).val := Subtype.coe_lt_coe.mpr
                    (f.lt_iff_lt.mpr (by simpa using hab))
                  exact Subtype.coe_lt_coe.mp (by change (f r).val + 1 < (f s).val + 1; omega)
        refine ⟨g, ?_⟩; symm
        change (∑ k : Fin (α.length + 1), Finsupp.single (g k) (a₀ :: α)[k.val].val) = _
        rw [Fin.sum_univ_succ]
        exact congrArg₂ (· + ·) (congrArg (Finsupp.single 1) (by simpa [a₀] using ha))
          (Finset.sum_congr rfl fun r _ ↦ rfl)
private lemma canonMonomial_apply (α : List ℕ+) (x : ℕ+) :
    canonMonomial α x = if h : x.val - 1 < α.length then α[x.val - 1].val else 0 := by
  rw [canonMonomial_def]; exact vecMonomial_apply (fun k : Fin α.length ↦ α[k.val].val) x
private noncomputable def antiCanonEquiv (α : List ℕ+) :
    (∀ j : Fin α.length, Fin (α[j].val + 1)) ≃ Finset.antidiagonal (canonMonomial α) where
  toFun v := ⟨(vecMonomial fun j ↦ (v j).val, vecMonomial fun j ↦ α[j].val - (v j).val), by
    rw [Finset.mem_antidiagonal, vecMonomial, vecMonomial, ← Finset.sum_add_distrib,
      canonMonomial_def]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finsupp.single_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (v j).isLt)]; rfl⟩
  invFun p := fun j ↦ ⟨p.val.1 j.val.succPNat, by
    have hp := congrArg (fun m : ℕ+ →₀ ℕ ↦ m j.val.succPNat) (Finset.mem_antidiagonal.mp p.property)
    have hcan : canonMonomial α j.val.succPNat = α[j.val].val := by
      rw [canonMonomial_apply, dite_eq_left (by change (j.val + 1) - 1 < α.length; simp)]; rfl
    rw [FunLike.coe_add, Pi.add_apply, hcan] at hp; change p.val.1 j.val.succPNat < α[j.val].val + 1
    omega⟩
  left_inv v := funext fun j ↦ Fin.ext <| by
    change vecMonomial (fun j ↦ (v j).val) j.val.succPNat = (v j).val
    rw [vecMonomial_apply, dite_eq_left (by change (j.val + 1) - 1 < α.length; simp)]; rfl
  right_inv p := by
    have hp := Finset.mem_antidiagonal.mp p.property; ext x
    · change vecMonomial (fun j ↦ p.val.1 j.val.succPNat) x = p.val.1 x
      have hxpos := x.pos; have h0 := congrArg (fun m : ℕ+ →₀ ℕ ↦ m x) hp
      rw [FunLike.coe_add, Pi.add_apply, canonMonomial_apply] at h0; rw [vecMonomial_apply]
      split_ifs with hx
      · exact congrArg p.val.1 (PNat.eq (by change (x.val - 1) + 1 = x.val; omega))
      · rw [dite_eq_right hx] at h0; omega
    · change vecMonomial (fun j ↦ α[j].val - p.val.1 j.val.succPNat) x = p.val.2 x
      have hxpos := x.pos; have h0 := congrArg (fun m : ℕ+ →₀ ℕ ↦ m x) hp
      rw [FunLike.coe_add, Pi.add_apply, canonMonomial_apply] at h0; rw [vecMonomial_apply]
      split_ifs with hx
      · have hxmk : (⟨x.val - 1, hx⟩ : Fin α.length).val.succPNat = x :=
          PNat.eq (by change (x.val - 1) + 1 = x.val; omega)
        rw [dite_eq_left hx] at h0
        change α[x.val - 1].val - p.val.1 (⟨x.val - 1, hx⟩ : Fin α.length).val.succPNat = p.val.2 x
        rw [hxmk]; omega
      · rw [dite_eq_right hx] at h0; omega
/-- Dual pairing compatibility for comultiplication in `NSym R` and multiplication in
`QSymSeries R` (Sweedler representation form):
$\langle a, fg \rangle = \sum_{(a)} \langle a_{(1)}, f \rangle \langle a_{(2)}, g \rangle$. -/
theorem nsymQSymSeriesPairing_mul_right_repr {R : Type*} [CommSemiring R] {ι : Type*} {a : NSym R}
    (repr : Coalgebra.Repr R a ι) (f g : QSymSeries R) :
    nsymQSymSeriesPairing R a (f * g) =
      ∑ i ∈ repr.index, nsymQSymSeriesPairing R (repr.left i) f *
        nsymQSymSeriesPairing R (repr.right i) g := by
  have hcomul : ∀ x : NSym R, nsymQSymSeriesPairing R x (f * g) =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ((nsymQSymSeriesPairing R).flip f)
        ((nsymQSymSeriesPairing R).flip g)) (Coalgebra.comul (R := R) x) := by
    suffices h : (nsymQSymSeriesPairing R).flip (f * g) =
        TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ((nsymQSymSeriesPairing R).flip f)
          ((nsymQSymSeriesPairing R).flip g)) ∘ₗ Coalgebra.comul from
      fun x ↦ LinearMap.congr_fun h x
    refine (basisH R).ext fun α ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, basisH_apply, comul_NSym_apply,
      comulNSym_HBasis, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply']
    classical
    rw [nsymQSymSeriesPairing_HBasis_apply, Subalgebra.coe_mul, MvPowerSeries.coeff_mul]
    symm; refine Finset.sum_bij (fun v _ ↦ (antiCanonEquiv α v).val)
      (fun v _ ↦ (antiCanonEquiv α v).property)
      (fun v₁ _ v₂ _ h ↦ (antiCanonEquiv α).injective (Subtype.ext h))
      (fun p hp ↦ ⟨(antiCanonEquiv α).symm ⟨p, hp⟩, mem_univ _,
        congrArg Subtype.val ((antiCanonEquiv α).apply_symm_apply ⟨p, hp⟩)⟩) fun v _ ↦ ?_
    rw [HSeq_eq_HBasis_flattenIntSeq (fun _ ↦ Int.natCast_nonneg _),
      HSeq_eq_HBasis_flattenIntSeq (fun _ ↦ Int.natCast_nonneg _),
      coeff_eq_nsymQSymSeriesPairing_HBasis f, coeff_eq_nsymQSymSeriesPairing_HBasis g]
    exact congrArg₂ (· * ·) (congrArg (fun γ ↦ nsymQSymSeriesPairing R (HBasis γ) f)
      (parikhComp_vecMonomial fun j ↦ (v j).val).symm)
      (congrArg (fun γ ↦ nsymQSymSeriesPairing R (HBasis γ) g)
        (parikhComp_vecMonomial fun j ↦ α[j].val - (v j).val).symm)
  rw [hcomul a, ← repr.eq, map_sum]; rfl
/-- Dual pairing compatibility for comultiplication in `NSym R` and multiplication in
`QSymSeries R`. -/
theorem nsymQSymSeriesPairing_mul_right {R : Type*} [CommSemiring R] (a : NSym R)
    (f g : QSymSeries R) :
    nsymQSymSeriesPairing R a (f * g) =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ((nsymQSymSeriesPairing R).flip f)
        ((nsymQSymSeriesPairing R).flip g)) (Coalgebra.comul (R := R) a) := by
  rw [nsymQSymSeriesPairing_mul_right_repr (Coalgebra.Repr.arbitrary R a) f g,
    ← (Coalgebra.Repr.arbitrary R a).eq, map_sum]; rfl
private noncomputable def tensorPairingSeries (R : Type*) [CommSemiring R] :
    (NSym R ⊗[R] NSym R) →ₗ[R] (QSymSeries R ⊗[R] QSymSeries R) →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a₁ a₂ ↦ TensorProduct.lift
      ((LinearMap.mul R R).compl₁₂ (nsymQSymSeriesPairing R a₁) (nsymQSymSeriesPairing R a₂)))
    (fun _ _ _ ↦ by ext f₁ f₂; simp) (fun _ _ _ ↦ by ext f₁ f₂; simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by ext f₁ f₂; simp [mul_add]) (fun _ _ _ ↦ by ext f₁ f₂; simp [mul_left_comm])
@[simp] private lemma tensorPairingSeries_tmul_tmul {R : Type*} [CommSemiring R]
    (a₁ a₂ : NSym R) (f₁ f₂ : QSymSeries R) :
    tensorPairingSeries R (a₁ ⊗ₜ[R] a₂) (f₁ ⊗ₜ[R] f₂) =
      nsymQSymSeriesPairing R a₁ f₁ * nsymQSymSeriesPairing R a₂ f₂ := by
  simp [tensorPairingSeries]
private lemma ext_tensorPairingSeries_right {R : Type*} [CommSemiring R]
    {T₁ T₂ : QSymSeries R ⊗[R] QSymSeries R}
    (h : ∀ a₁ a₂ : NSym R,
      tensorPairingSeries R (a₁ ⊗ₜ[R] a₂) T₁ = tensorPairingSeries R (a₁ ⊗ₜ[R] a₂) T₂) :
    T₁ = T₂ := by
  let B := (basisQSymMonomial R).tensorProduct (basisQSymMonomial R)
  apply B.repr.injective; ext ⟨α, β⟩
  have heval (T : QSymSeries R ⊗[R] QSymSeries R) :
      tensorPairingSeries R (HBasis α ⊗ₜ[R] HBasis β) T = B.repr T (α, β) := by
    conv_lhs => rw [← B.linearCombination_repr T]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp_rw [map_smul, B, Module.Basis.tensorProduct_apply', basisQSymMonomial_apply,
      tensorPairingSeries_tmul_tmul, nsymQSymSeriesPairing_HBasis_qsymMonomial, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    have h1 : ∀ p ∈ (B.repr T).support,
        (if β = p.2 then B.repr T p * if α = p.1 then (1 : R) else 0 else 0) =
          if p = (α, β) then B.repr T p else 0 := fun p _ ↦ by
      by_cases h1 : α = p.1 <;> by_cases h2 : β = p.2 <;> simp [h1, h2, Prod.ext_iff, eq_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    split_ifs with hmem; · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
  rw [← heval T₁, ← heval T₂, h (HBasis α) (HBasis β)]
private lemma comulQSymSeries_one {R : Type*} [CommSemiring R] :
    comulQSymSeries R (1 : QSymSeries R) = 1 := by
  rw [← qsymMonomial_nil R, comulQSymSeries_qsymMonomial]; simp [Algebra.TensorProduct.one_def]
private lemma tensorPairingSeries_comul {R : Type*} [CommSemiring R] (a b : NSym R)
    (f : QSymSeries R) :
    tensorPairingSeries R (a ⊗ₜ[R] b) (comulQSymSeries R f) =
      nsymQSymSeriesPairing R (a * b) f := by
  rw [nsymQSymSeriesPairing_mul_left, ← comul_QSymSeries_apply]
  induction (Coalgebra.comul (R := R) f) using TensorProduct.inductionOn with
  | tmul x y => simp | add x y hx hy => simp [hx, hy]
private lemma comulQSymSeries_mul {R : Type*} [CommSemiring R] (f g : QSymSeries R) :
    comulQSymSeries R (f * g) = comulQSymSeries R f * comulQSymSeries R g := by
  apply ext_tensorPairingSeries_right; intro a b
  let ra := Coalgebra.Repr.arbitrary R a; let rb := Coalgebra.Repr.arbitrary R b
  let rf := Coalgebra.Repr.arbitrary R f; let rg := Coalgebra.Repr.arbitrary R g
  have hf := rf.eq; have hg := rg.eq; rw [comul_QSymSeries_apply] at hf hg
  have h2 : tensorPairingSeries R (a ⊗ₜ[R] b) (comulQSymSeries R f * comulQSymSeries R g) =
      ∑ i ∈ rf.index, ∑ j ∈ rg.index, nsymQSymSeriesPairing R a (rf.left i * rg.left j) *
        nsymQSymSeriesPairing R b (rf.right i * rg.right j) := by
    rw [← hf, ← hg, Finset.sum_mul]; simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      map_sum, tensorPairingSeries_tmul_tmul]
  rw [tensorPairingSeries_comul, h2, nsymQSymSeriesPairing_mul_right_repr (ra.mul rb)]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product]
  calc
    ∑ x ∈ ra.index, ∑ y ∈ rb.index, nsymQSymSeriesPairing R (ra.left x * rb.left y) f *
        nsymQSymSeriesPairing R (ra.right x * rb.right y) g
      = ∑ x ∈ ra.index, ∑ y ∈ rb.index, ∑ i ∈ rf.index, ∑ j ∈ rg.index,
          (nsymQSymSeriesPairing R (ra.left x) (rf.left i) *
           nsymQSymSeriesPairing R (ra.right x) (rg.left j)) *
          (nsymQSymSeriesPairing R (rb.left y) (rf.right i) *
           nsymQSymSeriesPairing R (rb.right y) (rg.right j)) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [nsymQSymSeriesPairing_mul_left_repr _ _ rf,
            nsymQSymSeriesPairing_mul_left_repr _ _ rg, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i ∈ rf.index, ∑ j ∈ rg.index,
          (∑ x ∈ ra.index, nsymQSymSeriesPairing R (ra.left x) (rf.left i) *
            nsymQSymSeriesPairing R (ra.right x) (rg.left j)) *
          (∑ y ∈ rb.index, nsymQSymSeriesPairing R (rb.left y) (rf.right i) *
            nsymQSymSeriesPairing R (rb.right y) (rg.right j)) := by
        simp_rw [Finset.sum_comm (s := rb.index), Finset.sum_comm (s := ra.index)]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [← nsymQSymSeriesPairing_mul_right_repr ra, ← nsymQSymSeriesPairing_mul_right_repr rb]
/-- Bialgebra structure on `QSymSeries R` extending `NSym.instCoalgebraQSymSeries`. -/
noncomputable instance instBialgebraQSymSeries (R : Type*) [CommSemiring R] :
    Bialgebra R (QSymSeries R) :=
  Bialgebra.mk' R (QSymSeries R)
    (by simp [counit_QSymSeries_apply, counitQSymSeries_apply])
    (by intro f g; simp [counit_QSymSeries_apply, counitQSymSeries_apply])
    (by exact comulQSymSeries_one) (by intro f g; exact comulQSymSeries_mul f g)
private lemma sum_filter_pair_pairing_eq {S : Type*} [CommRing S] (u v : List ℕ+)
    (s : Finset (List ℕ+ × List ℕ+)) :
    (∑ p ∈ s, (if u = p.1 then (1 : S) else 0) * (if v = p.2 then 1 else 0)) =
      if (u, v) ∈ s then 1 else 0 := by
  classical
  have h1 : ∀ p ∈ s, ((if u = p.1 then (1 : S) else 0) * if v = p.2 then 1 else 0) =
      if (u, v) = p then 1 else 0 := fun p _ ↦ by
    by_cases h1 : u = p.1 <;> by_cases h2 : v = p.2 <;> simp [h1, h2, Prod.ext_iff]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
/-- Comultiplication of Gessel's fundamental series $F_\alpha$ via concatenation and
near-concatenation decompositions. -/
theorem comulQSymSeries_fundamentalQSymSeries {S : Type*} [CommRing S] (α : List ℕ+) :
    let comps := (range (compWeight α + 1)).biUnion compsOfWeight
    comulQSymSeries S (fundamentalQSymSeries S α) =
      (∑ p ∈ (comps ×ˢ comps).filter (fun p ↦ p.1 ++ p.2 = α),
        fundamentalQSymSeries S p.1 ⊗ₜ[S] fundamentalQSymSeries S p.2) +
      (∑ p ∈ (comps ×ˢ comps).filter (fun p ↦ p.1 ≠ [] ∧ p.2 ≠ [] ∧ nearConcat p.1 p.2 = α),
        fundamentalQSymSeries S p.1 ⊗ₜ[S] fundamentalQSymSeries S p.2) := by
  classical
  intro comps; apply ext_tensorPairingSeries_right; intro a b; rw [tensorPairingSeries_comul]
  set T : QSymSeries S ⊗[S] QSymSeries S :=
    (∑ p ∈ (comps ×ˢ comps).filter (fun p ↦ p.1 ++ p.2 = α),
      fundamentalQSymSeries S p.1 ⊗ₜ[S] fundamentalQSymSeries S p.2) +
    (∑ p ∈ (comps ×ˢ comps).filter (fun p ↦ p.1 ≠ [] ∧ p.2 ≠ [] ∧ nearConcat p.1 p.2 = α),
      fundamentalQSymSeries S p.1 ⊗ₜ[S] fundamentalQSymSeries S p.2)
  let LHS : NSym S →ₗ[S] NSym S →ₗ[S] S :=
    LinearMap.mk₂ S (fun x y ↦ nsymQSymSeriesPairing S (x * y) (fundamentalQSymSeries S α))
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp)
  let RHS : NSym S →ₗ[S] NSym S →ₗ[S] S :=
    LinearMap.mk₂ S (fun x y ↦ tensorPairingSeries S (x ⊗ₜ[S] y) T)
      (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
      (fun c x y ↦ by rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
  suffices hEq : LHS = RHS from LinearMap.congr_fun (LinearMap.congr_fun hEq a) b
  refine (basisR S).ext fun u ↦ (basisR S).ext fun v ↦ ?_
  simp only [LHS, RHS, LinearMap.mk₂_apply, basisR_apply, T, map_add, map_sum,
    tensorPairingSeries_tmul_tmul, nsymQSymSeriesPairing_RBasis_fundamentalQSymSeries]
  rw [sum_filter_pair_pairing_eq u v, sum_filter_pair_pairing_eq u v]
  have hmem1 : (u, v) ∈ (comps ×ˢ comps).filter (fun p ↦ p.1 ++ p.2 = α) ↔ u ++ v = α :=
    ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ by
      have hw := congrArg compWeight h; rw [compWeight_append] at hw
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨compWeight u, mem_range.mpr
        (by omega), mem_compsOfWeight_iff.mpr rfl⟩, mem_biUnion.mpr ⟨compWeight v, mem_range.mpr
        (by omega), mem_compsOfWeight_iff.mpr rfl⟩⟩, h⟩⟩
  have hmem2 : (u, v) ∈ (comps ×ˢ comps).filter
      (fun p ↦ p.1 ≠ [] ∧ p.2 ≠ [] ∧ nearConcat p.1 p.2 = α) ↔
      u ≠ [] ∧ v ≠ [] ∧ nearConcat u v = α :=
    ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ by
      have hw := congrArg compWeight h.2.2; rw [compWeight_nearConcat] at hw
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨compWeight u, mem_range.mpr
        (by omega), mem_compsOfWeight_iff.mpr rfl⟩, mem_biUnion.mpr ⟨compWeight v, mem_range.mpr
        (by omega), mem_compsOfWeight_iff.mpr rfl⟩⟩, h⟩⟩
  simp only [hmem1, hmem2]
  by_cases hu : u = []; · subst hu; simp
  by_cases hv : v = []; · subst hv; simp
  rw [RBasis_mul hu hv, map_add, LinearMap.add_apply,
    nsymQSymSeriesPairing_RBasis_fundamentalQSymSeries,
    nsymQSymSeriesPairing_RBasis_fundamentalQSymSeries]; simp [hu, hv]

end QSymSeriesBialgebra

section QSymSeriesHopfAlgebra
/-- The antipode candidate $S : \mathrm{QSymSeries}(R) \to_R \mathrm{QSymSeries}(R)$ sending
$F_\alpha \mapsto (-1)^{|\alpha|} F_{\omega(\alpha)}$. -/
noncomputable def antipodeQSymSeries (R : Type*) [CommRing R] : QSymSeries R →ₗ[R] QSymSeries R :=
  (basisQSymFundamental R).constr R fun α ↦
    (-1 : R) ^ compWeight α • fundamentalQSymSeries R (compOmega α)
/-- Definitional expansion of `NSym.antipodeQSymSeries`. -/
theorem antipodeQSymSeries_def (R : Type*) [CommRing R] :
    antipodeQSymSeries R = (basisQSymFundamental R).constr R fun α ↦
      (-1 : R) ^ compWeight α • fundamentalQSymSeries R (compOmega α) := by rfl
@[simp] theorem antipodeQSymSeries_fundamentalQSymSeries {R : Type*} [CommRing R] (α : List ℕ+) :
    antipodeQSymSeries R (fundamentalQSymSeries R α) =
      (-1 : R) ^ compWeight α • fundamentalQSymSeries R (compOmega α) := by
  rw [antipodeQSymSeries_def, ← basisQSymFundamental_apply R α, Module.Basis.constr_basis]
private lemma nsymQSymSeriesPairing_antipodeQSymSeries {R : Type*} [CommRing R] (a : NSym R)
    (f : QSymSeries R) :
    nsymQSymSeriesPairing R (HopfAlgebra.antipode R a) f =
      nsymQSymSeriesPairing R a (antipodeQSymSeries R f) := by
  suffices h : (nsymQSymSeriesPairing R).comp (HopfAlgebra.antipode R : NSym R →ₗ[R] NSym R) =
      (nsymQSymSeriesPairing R).compl₂ (antipodeQSymSeries R) from
    LinearMap.congr_fun (LinearMap.congr_fun h a) f
  refine (basisR R).ext fun α ↦ (basisQSymFundamental R).ext fun β ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, basisR_apply,
    basisQSymFundamental_apply, antipode_NSym_RBasis, antipodeQSymSeries_fundamentalQSymSeries,
    map_smul, LinearMap.smul_apply, smul_eq_mul, nsymQSymSeriesPairing_RBasis_fundamentalQSymSeries]
  by_cases h : compOmega α = β
  · simp [show α = compOmega β by rw [← h, compOmega_compOmega]]
  · simp [h, show α ≠ compOmega β from fun e ↦ h (by rw [e, compOmega_compOmega])]
private lemma qsymSeries_mul_antipode_conv {R : Type*} [CommRing R] (isLeft : Bool) :
    LinearMap.mul' R (QSymSeries R) ∘ₗ
        (if isLeft then (antipodeQSymSeries R).rTensor (QSymSeries R)
          else (antipodeQSymSeries R).lTensor (QSymSeries R)) ∘ₗ Coalgebra.comul =
      (Algebra.linearMap R (QSymSeries R)) ∘ₗ Coalgebra.counit := by
  ext f : 1; apply ext_pairing_series_right; intro a; simp only [LinearMap.comp_apply]
  let ra := Coalgebra.Repr.arbitrary R a; let rf := Coalgebra.Repr.arbitrary R f
  rw [show nsymQSymSeriesPairing R a ((Algebra.linearMap R (QSymSeries R))
        (Coalgebra.counit (R := R) f)) =
      Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) f by
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      nsymQSymSeriesPairing_one_right, smul_eq_mul, mul_comm]]
  have hstep (x y : QSymSeries R → QSymSeries R) (sx sy : NSym R → NSym R)
      (hx : ∀ u v, nsymQSymSeriesPairing R u (x v) = nsymQSymSeriesPairing R (sx u) v)
      (hy : ∀ u v, nsymQSymSeriesPairing R u (y v) = nsymQSymSeriesPairing R (sy u) v) :
      (∑ j ∈ rf.index, nsymQSymSeriesPairing R a (x (rf.left j) * y (rf.right j))) =
        nsymQSymSeriesPairing R (∑ i ∈ ra.index, sx (ra.left i) * sy (ra.right i)) f := by
    calc
      ∑ j ∈ rf.index, nsymQSymSeriesPairing R a (x (rf.left j) * y (rf.right j))
        = ∑ j ∈ rf.index, ∑ i ∈ ra.index, nsymQSymSeriesPairing R (ra.left i) (x (rf.left j)) *
            nsymQSymSeriesPairing R (ra.right i) (y (rf.right j)) :=
          Finset.sum_congr rfl fun j _ ↦ nsymQSymSeriesPairing_mul_right_repr ra _ _
      _ = ∑ i ∈ ra.index, ∑ j ∈ rf.index, nsymQSymSeriesPairing R (sx (ra.left i)) (rf.left j) *
            nsymQSymSeriesPairing R (sy (ra.right i)) (rf.right j) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            by rw [hx, hy]
      _ = ∑ i ∈ ra.index, nsymQSymSeriesPairing R (sx (ra.left i) * sy (ra.right i)) f :=
          Finset.sum_congr rfl fun i _ ↦ (nsymQSymSeriesPairing_mul_left_repr _ _ rf).symm
      _ = _ := by rw [← LinearMap.sum_apply, ← map_sum]
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← rf.eq, map_sum, map_sum, map_sum]
    change (∑ j ∈ rf.index,
      nsymQSymSeriesPairing R a (rf.left j * antipodeQSymSeries R (rf.right j))) = _
    have hs := hstep id (antipodeQSymSeries R) id (HopfAlgebra.antipode R) (fun _ _ ↦ rfl)
      fun u v ↦ (nsymQSymSeriesPairing_antipodeQSymSeries u v).symm
    dsimp only [id_eq] at hs
    rw [hs, HopfAlgebra.sum_mul_antipode_eq_smul, map_smul, LinearMap.smul_apply,
      nsymQSymSeriesPairing_one_left, smul_eq_mul]
  · simp only [↓reduceIte]; rw [← rf.eq, map_sum, map_sum, map_sum]
    change (∑ j ∈ rf.index,
      nsymQSymSeriesPairing R a (antipodeQSymSeries R (rf.left j) * rf.right j)) = _
    have hs := hstep (antipodeQSymSeries R) id (HopfAlgebra.antipode R) id
      (fun u v ↦ (nsymQSymSeriesPairing_antipodeQSymSeries u v).symm) (fun _ _ ↦ rfl)
    dsimp only [id_eq] at hs
    rw [hs, HopfAlgebra.sum_antipode_mul_eq_smul, map_smul, LinearMap.smul_apply,
      nsymQSymSeriesPairing_one_left, smul_eq_mul]
/-- Hopf algebra structure on `QSymSeries R` over any commutative ring $R$. -/
noncomputable instance instHopfAlgebraQSymSeries (R : Type*) [CommRing R] :
    HopfAlgebra R (QSymSeries R) where
  antipode := antipodeQSymSeries R
  mul_antipode_rTensor_comul := by
    have h := qsymSeries_mul_antipode_conv (R := R) true; simp only [↓reduceIte] at h; exact h
  mul_antipode_lTensor_comul := by
    have h := qsymSeries_mul_antipode_conv (R := R) false
    simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
/-- Definitional equality for `HopfAlgebra.antipode` on `QSymSeries R`. -/
theorem antipode_QSymSeries_def (R : Type*) [CommRing R] :
    (HopfAlgebra.antipode R : QSymSeries R →ₗ[R] QSymSeries R) = antipodeQSymSeries R := by rfl
/-- Evaluation of `HopfAlgebra.antipode` on `QSymSeries R` via `NSym.antipodeQSymSeries`. -/
theorem antipode_QSymSeries_apply (R : Type*) [CommRing R] (f : QSymSeries R) :
    HopfAlgebra.antipode R f = antipodeQSymSeries R f := by rfl
@[simp] theorem antipode_fundamentalQSymSeries (R : Type*) [CommRing R] (α : List ℕ+) :
    HopfAlgebra.antipode R (fundamentalQSymSeries R α) =
      (-1 : R) ^ compWeight α • fundamentalQSymSeries R (compOmega α) :=
  antipodeQSymSeries_fundamentalQSymSeries α
/-- Involutivity of the antipode on `QSymSeries R`: $S(S(f)) = f$. -/
theorem antipode_QSymSeries_antipode (R : Type*) [CommRing R] (f : QSymSeries R) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R f) = f := by
  let S2 : QSymSeries R →ₗ[R] QSymSeries R :=
    (HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R)
  change S2 f = (LinearMap.id : QSymSeries R →ₗ[R] QSymSeries R) f
  refine LinearMap.congr_fun ((basisQSymFundamental R).ext fun α ↦ ?_) f
  simp [S2, basisQSymFundamental_apply, antipode_fundamentalQSymSeries, smul_smul, ← pow_add,
    ← two_mul]
/-- Adjointness of the antipodes under `NSym.nsymQSymSeriesPairing`:
$\langle S(a), f \rangle = \langle a, S(f) \rangle$. -/
theorem nsymQSymSeriesPairing_antipode {R : Type*} [CommRing R] (a : NSym R) (f : QSymSeries R) :
    nsymQSymSeriesPairing R (HopfAlgebra.antipode R a) f =
      nsymQSymSeriesPairing R a (HopfAlgebra.antipode R f) :=
  nsymQSymSeriesPairing_antipodeQSymSeries a f
private lemma compPartialSums_reverse (α : List ℕ+) :
    compPartialSums α.reverse = (compPartialSums α).image (compWeight α - ·) := by
  induction α with | nil => simp | cons a t ih =>
    by_cases ht : t = []; · subst ht; simp
    rw [List.reverse_cons, compPartialSums_append (by simpa using ht) (List.cons_ne_nil a []),
      show a :: t = [a] ++ t from rfl, compPartialSums_append (List.cons_ne_nil a []) ht, ih]
    simp only [compPartialSums_singleton, compWeight_reverse, compWeight_singleton, empty_union,
      compWeight_append, image_empty, insert_empty_eq]
    ext x; simp only [mem_union, mem_singleton, mem_image, mem_insert]
    refine ⟨fun h ↦ ?_, fun ⟨z, hz, hxz⟩ ↦ ?_⟩
    · rcases h with ⟨y, hy, rfl⟩ | rfl
      · have := (mem_Ico.mp (compPartialSums_subset_Ico t hy)).2
        exact ⟨a.val + y, Or.inr ⟨y, hy, rfl⟩, by omega⟩
      · exact ⟨a.val, Or.inl rfl, by omega⟩
    · rcases hz with rfl | ⟨y, hy, rfl⟩
      · exact Or.inr (by omega)
      · have := (mem_Ico.mp (compPartialSums_subset_Ico t hy)).2; exact Or.inl ⟨y, hy, by omega⟩
private lemma coarsens_reverse_iff {α β : List ℕ+} :
    Coarsens α.reverse β.reverse ↔ Coarsens α β := by
  rw [compPartialSums_coarsens_iff, compPartialSums_coarsens_iff, compWeight_reverse,
    compWeight_reverse]
  refine and_congr_right fun hw ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxI := mem_Ico.mp (compPartialSums_subset_Ico β hx)
    have hmem := h (by rw [compPartialSums_reverse, mem_image]; exact ⟨x, hx, rfl⟩)
    rw [compPartialSums_reverse, mem_image] at hmem; rcases hmem with ⟨y, hy, _⟩
    have hyI := mem_Ico.mp (compPartialSums_subset_Ico α hy); exact (show y = x by omega) ▸ hy
  · rw [compPartialSums_reverse, mem_image] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩; exact ⟨y, h hy, by rw [hw]⟩
private lemma sum_powerset_neg_one_filter_subset {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (A I : Finset ι) (hAI : A ⊆ I) :
    (∑ D ∈ I.powerset.filter (A ⊆ ·), (-1 : R) ^ D.card) =
      if A = I then (-1 : R) ^ I.card else 0 := by
  classical
  have hbij : (∑ D ∈ I.powerset.filter (A ⊆ ·), (-1 : R) ^ D.card) =
      ∑ T ∈ (I \ A).powerset, (-1 : R) ^ (A.card + T.card) :=
    Finset.sum_bij' (fun D _ ↦ D \ A) (fun T _ ↦ A ∪ T)
      (fun D hD ↦ mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hD).1)
        Subset.rfl))
      (fun T hT ↦ mem_filter.mpr ⟨mem_powerset.mpr (union_subset hAI
        ((mem_powerset.mp hT).trans sdiff_subset)), subset_union_left⟩)
      (fun D hD ↦ union_sdiff_of_subset (mem_filter.mp hD).2) (fun T hT ↦
        union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right (mem_powerset.mp hT)))
      fun D hD ↦ by rw [← card_sdiff_add_card_eq_card (mem_filter.mp hD).2, add_comm]
  rw [hbij]; simp_rw [pow_add, ← Finset.mul_sum]
  rw [show (∑ T ∈ (I \ A).powerset, (-1 : R) ^ T.card) = (0 : R) ^ (I \ A).card by
    simpa [one_pow] using (Finset.sum_pow_mul_eq_add_pow (-1 : R) (1 : R) (I \ A))]
  by_cases h : A = I
  · subst h; simp
  · simp [h, zero_pow (Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr fun hIA ↦
      h (Subset.antisymm hAI hIA)))]
/-- Takeuchi–Ehrenborg antipode formula on monomial quasisymmetric power series:
$S(M_\alpha) = (-1)^{\ell(\alpha)} \sum_{\gamma \in \mathrm{coarsenings}(\alpha^{\mathrm{rev}})}
M_\gamma$. -/
theorem antipode_qsymMonomial (R : Type*) [CommRing R] (α : List ℕ+) :
    HopfAlgebra.antipode R (qsymMonomial R α) =
      (-1 : R) ^ α.length • ∑ γ ∈ coarsenings α.reverse, qsymMonomial R γ := by
  classical
  set n := compWeight α
  have hlhs : HopfAlgebra.antipode R (qsymMonomial R α) =
      ∑ γ ∈ (compsOfWeight n).filter (Coarsens · α), ∑ δ ∈ compsOfWeight n,
        (if Coarsens γ α ∧ Coarsens δ (compOmega γ) then
          ((-1 : R) ^ (γ.length - α.length + n)) else 0) • qsymMonomial R δ := by
    rw [qsymMonomial_eq_sum_fundamentalQSymSeries, map_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [map_smul, antipode_fundamentalQSymSeries, fundamentalQSymSeries_def, Finset.smul_sum,
      Finset.smul_sum, compWeight_compOmega, mem_compsOfWeight_iff.mp (mem_filter.mp hγ).1,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp [(mem_filter.mp hγ).2, smul_smul, pow_add]
  have hrhs : ((-1 : R) ^ α.length • ∑ δ ∈ coarsenings α.reverse, qsymMonomial R δ) =
      ∑ δ ∈ compsOfWeight n,
        (if δ ∈ coarsenings α.reverse then (-1 : R) ^ α.length else 0) • qsymMonomial R δ := by
    rw [Finset.smul_sum]; simp_rw [ite_smul, zero_smul]; rw [Finset.sum_ite_mem]
    have hflt : compsOfWeight n ∩ coarsenings α.reverse = coarsenings α.reverse := by
      rw [Finset.inter_eq_right]; intro δ hδ; rw [mem_compsOfWeight_iff]
      have := (compPartialSums_coarsens_iff.mp (mem_coarsenings_iff.mp hδ)).1
      rw [compWeight_reverse] at this; exact this.symm
    rw [hflt]
  rw [hlhs, Finset.sum_comm, hrhs]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_; rw [← Finset.sum_smul]; congr 1
  have hδw : compWeight δ = n := mem_compsOfWeight_iff.mp hδ
  by_cases hn : n = 0
  · obtain rfl : α = [] := compWeight_eq_zero_iff.mp hn
    obtain rfl : δ = [] := compWeight_eq_zero_iff.mp (hδw.trans hn)
    have hu : (compsOfWeight (compWeight ([] : List ℕ+))).filter (Coarsens · []) = {[]} := by
      ext x; simp only [mem_filter, mem_compsOfWeight_iff, compWeight_nil, compWeight_eq_zero_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by simp [h], fun h ↦ by
        rw [mem_singleton] at h; subst h; exact ⟨rfl, coarsens_refl []⟩⟩
    rw [hu]; simp [n, coarsens_refl]
  · have hαlen1 : 1 ≤ α.length := List.length_pos_iff_ne_nil.mpr (fun e ↦ hn (by simp [n, e]))
    have hαlenn : α.length ≤ n := length_le_compWeight α
    let A : Finset ℕ := compPartialSums α.reverse ∪ (Ico 1 n \ compPartialSums δ)
    have hAI : A ⊆ Ico 1 n := union_subset
      ((compPartialSums_subset_Ico α.reverse).trans (by simp [n])) sdiff_subset
    have hbij :
        (∑ γ ∈ (compsOfWeight n).filter (Coarsens · α),
          if Coarsens γ α ∧ Coarsens δ (compOmega γ) then
            (-1 : R) ^ (γ.length - α.length + n) else 0) =
        ∑ D ∈ (Ico 1 n).powerset.filter (A ⊆ ·),
          (-1 : R) ^ (n + 1 - α.length) * (-1 : R) ^ D.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun γ _ ↦ compPartialSums γ.reverse)
        (fun γ hγ ↦ ?_) (fun γ₁ hγ₁ γ₂ hγ₂ h ↦ ?_) (fun D hD ↦ ?_) (fun γ hγ ↦ ?_)
      · have hγw : compWeight γ = n :=
          mem_compsOfWeight_iff.mp (mem_filter.mp (mem_filter.mp hγ).1).1
        have hγα := (mem_filter.mp (mem_filter.mp hγ).1).2; have hδγ := (mem_filter.mp hγ).2.2
        rw [mem_filter, mem_powerset]
        refine ⟨(compPartialSums_subset_Ico γ.reverse).trans (by simp [hγw]), union_subset
          (compPartialSums_coarsens_iff.mp (coarsens_reverse_iff.mpr hγα)).2 fun x hx ↦ ?_⟩
        have hx' := mem_sdiff.mp hx
        have hnot : x ∉ compPartialSums (compOmega γ) := fun hmem ↦
          hx'.2 ((compPartialSums_coarsens_iff.mp hδγ).2 hmem)
        rw [compPartialSums_compOmega, hγw, mem_sdiff] at hnot
        exact by_contra fun hxrev ↦ hnot ⟨hx'.1, hxrev⟩
      · have hw1 : compWeight γ₁.reverse = n := by
          rw [compWeight_reverse]; exact mem_compsOfWeight_iff.mp
            (mem_filter.mp (mem_filter.mp hγ₁).1).1
        have hw2 : compWeight γ₂.reverse = n := by
          rw [compWeight_reverse]; exact mem_compsOfWeight_iff.mp
            (mem_filter.mp (mem_filter.mp hγ₂).1).1
        exact List.reverse_injective <|
          eq_of_compWeight_eq_of_compPartialSums_eq (hw1.trans hw2.symm) h
      · obtain ⟨η, hηw, hηD⟩ : ∃ η : List ℕ+, compWeight η = n ∧ compPartialSums η = D :=
          ⟨((compsOfWeightEquivPowerset n).symm ⟨D, (mem_filter.mp hD).1⟩).val,
            ((compsOfWeightEquivPowerset n).symm ⟨D, (mem_filter.mp hD).1⟩).property, by
              have hcoe := compsOfWeightEquivPowerset_apply_coe n
                ((compsOfWeightEquivPowerset n).symm ⟨D, (mem_filter.mp hD).1⟩)
              rw [Equiv.apply_symm_apply] at hcoe; exact hcoe.symm⟩
        have hAD := (mem_filter.mp hD).2
        have hηα : Coarsens η.reverse α := by
          rw [← coarsens_reverse_iff, List.reverse_reverse, compPartialSums_coarsens_iff, hηw]
          exact ⟨by simp [n], hηD.symm ▸ Finset.union_subset_left hAD⟩
        have hδη : Coarsens δ (compOmega η.reverse) := by
          rw [compPartialSums_coarsens_iff, compWeight_compOmega, compWeight_reverse, hηw, hδw,
            compPartialSums_compOmega, compWeight_reverse, List.reverse_reverse, hηD]
          refine ⟨rfl, fun x hx ↦ ?_⟩; rw [mem_sdiff] at hx
          exact by_contra fun hxδ ↦
            hx.2 (hAD (mem_union_right _ (mem_sdiff.mpr ⟨by rw [hηw] at hx; exact hx.1, hxδ⟩)))
        refine ⟨η.reverse, mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_compsOfWeight_iff.mpr (by simpa using hηw), hηα⟩, hηα, hδη⟩, by simp [hηD]⟩
      · have hγα := (mem_filter.mp (mem_filter.mp hγ).1).2
        have hlen : α.length ≤ γ.length := by
          obtain ⟨S, rfl⟩ := hγα
          have := length_coarsenComp γ S; have := Finset.card_le_univ S
          rw [Fintype.card_fin] at this; omega
        rw [← pow_add, card_compPartialSums, List.length_reverse]; congr 1; omega
    rw [hbij, ← Finset.mul_sum, sum_powerset_neg_one_filter_subset A (Ico 1 n) hAI]
    have hAIeq : A = Ico 1 n ↔ δ ∈ coarsenings α.reverse := by
      rw [mem_coarsenings_iff, compPartialSums_coarsens_iff, compWeight_reverse, hδw]
      refine ⟨fun h ↦ ⟨rfl, fun x hx ↦ ?_⟩, fun ⟨_, hsub⟩ ↦ Subset.antisymm hAI fun x hx ↦ ?_⟩
      · have hxmem : x ∈ Ico 1 n := by rw [← hδw]; exact compPartialSums_subset_Ico δ hx
        rcases mem_union.mp (h.symm ▸ hxmem) with hα | hnot
        · exact hα
        · exact absurd hx (mem_sdiff.mp hnot).2
      · by_cases hxδ : x ∈ compPartialSums δ
        · exact mem_union_left _ (hsub hxδ)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hxδ⟩)
    by_cases hco : δ ∈ coarsenings α.reverse
    · have hAeq : A = Ico 1 n := hAIeq.mpr hco
      rw [ite_eq_left_iff.mpr (fun e ↦ absurd hAeq e),
        ite_eq_left_iff.mpr (fun e ↦ absurd hco e), Nat.card_Ico, ← pow_add,
        show n + 1 - α.length + (n - 1) = 2 * (n - α.length) + α.length by omega, pow_add,
        pow_mul]; norm_num
    · have hAne : A ≠ Ico 1 n := fun e ↦ hco (hAIeq.mp e)
      rw [ite_eq_right_iff.mpr (fun e ↦ absurd e hAne),
        ite_eq_right_iff.mpr (fun e ↦ absurd e hco), mul_zero]
/-- Coordinate formula for the antipode in `NSym R` on the $H$-basis:
$[H_\alpha](S(H_\beta)) = (-1)^{\ell(\alpha)}$ if $\alpha^{\mathrm{rev}}$ refines $\beta$, and $0$
otherwise. -/
theorem coeffH_antipode_NSym_HBasis {R : Type*} [CommRing R] (α β : List ℕ+)
    [Decidable (Coarsens α.reverse β)] :
    coeffH α (HopfAlgebra.antipode R (HBasis β : NSym R)) =
      if Coarsens α.reverse β then (-1 : R) ^ α.length else 0 := by
  classical
  rw [← nsymQSymSeriesPairing_apply_qsymMonomial, nsymQSymSeriesPairing_antipode,
    antipode_qsymMonomial, map_smul, map_sum, smul_eq_mul]
  simp_rw [nsymQSymSeriesPairing_HBasis_qsymMonomial]
  rw [show (∑ γ ∈ coarsenings α.reverse, (if β = γ then (1 : R) else 0)) =
      if β ∈ coarsenings α.reverse then 1 else 0 by simp [Finset.sum_ite_eq]]
  by_cases h : Coarsens α.reverse β
  · have hm : β ∈ coarsenings α.reverse := mem_coarsenings_iff.mpr h
    rw [ite_eq_left_iff.mpr (fun e ↦ absurd hm e), ite_eq_left_iff.mpr (fun e ↦ absurd h e),
      mul_one]
  · have hm : β ∉ coarsenings α.reverse := fun m ↦ h (mem_coarsenings_iff.mp m)
    rw [ite_eq_right_iff.mpr (fun e ↦ absurd e hm), ite_eq_right_iff.mpr (fun e ↦ absurd e h),
      mul_zero]

end QSymSeriesHopfAlgebra

/-! ### 3. Skewing / Adjoint Action $g^\perp$ on `QSymSeries R` -/

section SkewingAction
/-- The skewing (left-multiplication adjoint) operator $g^\perp : \mathrm{QSymSeries}(R) \to_R
\mathrm{QSymSeries}(R)$ defined by $g^\perp f = \sum_{(f)} \langle g, f_{(1)} \rangle f_{(2)}$,
satisfying $\langle a, g^\perp f \rangle = \langle g a, f \rangle$. -/
noncomputable def perpSeriesOp (R : Type*) [CommSemiring R] (g : NSym R) :
    QSymSeries R →ₗ[R] QSymSeries R :=
  TensorProduct.lid R (QSymSeries R) ∘ₗ
    (nsymQSymSeriesPairing R g).rTensor (QSymSeries R) ∘ₗ Coalgebra.comul
/-- Definitional expansion of `NSym.perpSeriesOp`. -/
theorem perpSeriesOp_def (R : Type*) [CommSemiring R] (g : NSym R) :
    perpSeriesOp R g = TensorProduct.lid R (QSymSeries R) ∘ₗ
      (nsymQSymSeriesPairing R g).rTensor (QSymSeries R) ∘ₗ Coalgebra.comul := by rfl

section
variable {R : Type*} [CommSemiring R]
/-- Sweedler expansion: $g^\perp f = \sum_{(f)} \langle g, f_{(1)} \rangle f_{(2)}$. -/
theorem perpSeriesOp_apply_eq_sum_repr {g : NSym R} {f : QSymSeries R} {ι : Type*}
    (repr : Coalgebra.Repr R f ι) :
    perpSeriesOp R g f =
      ∑ i ∈ repr.index, nsymQSymSeriesPairing R g (repr.left i) • repr.right i := by
  rw [perpSeriesOp_def, LinearMap.comp_apply, LinearMap.comp_apply, ← repr.eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl
/-- Adjointness of `NSym.perpSeriesOp`: $\langle a, g^\perp f \rangle = \langle g a, f \rangle$. -/
theorem nsymQSymSeriesPairing_perpSeriesOp (a g : NSym R) (f : QSymSeries R) :
    nsymQSymSeriesPairing R a (perpSeriesOp R g f) = nsymQSymSeriesPairing R (g * a) f := by
  rw [perpSeriesOp_apply_eq_sum_repr (Coalgebra.Repr.arbitrary R f), map_sum,
    nsymQSymSeriesPairing_mul_left_repr g a (Coalgebra.Repr.arbitrary R f)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
/-- Anti-associativity of the right action $(gh)^\perp f = h^\perp (g^\perp f)$. -/
theorem perpSeriesOp_mul (g h : NSym R) (f : QSymSeries R) :
    perpSeriesOp R (g * h) f = perpSeriesOp R h (perpSeriesOp R g f) := by
  apply ext_pairing_series_right; intro a
  rw [nsymQSymSeriesPairing_perpSeriesOp, nsymQSymSeriesPairing_perpSeriesOp,
    nsymQSymSeriesPairing_perpSeriesOp, mul_assoc]
@[simp] theorem perpSeriesOp_one (f : QSymSeries R) : perpSeriesOp R 1 f = f := by
  apply ext_pairing_series_right; intro a; rw [nsymQSymSeriesPairing_perpSeriesOp, one_mul]
@[simp] theorem perpSeriesOp_zero (f : QSymSeries R) : perpSeriesOp R 0 f = 0 := by
  apply ext_pairing_series_right; intro a
  rw [nsymQSymSeriesPairing_perpSeriesOp, zero_mul, map_zero, LinearMap.zero_apply, map_zero]
/-- Additivity of `NSym.perpSeriesOp` in the `NSym R` parameter. -/
theorem perpSeriesOp_add (g h : NSym R) (f : QSymSeries R) :
    perpSeriesOp R (g + h) f = perpSeriesOp R g f + perpSeriesOp R h f := by
  apply ext_pairing_series_right; intro a; simp [nsymQSymSeriesPairing_perpSeriesOp, add_mul]
/-- Scalar compatibility of `NSym.perpSeriesOp` in the `NSym R` parameter. -/
theorem perpSeriesOp_smul (c : R) (g : NSym R) (f : QSymSeries R) :
    perpSeriesOp R (c • g) f = c • perpSeriesOp R g f := by
  apply ext_pairing_series_right; intro a
  simp [nsymQSymSeriesPairing_perpSeriesOp, Algebra.smul_mul_assoc]
/-- Prefix-stripping formula for $H_\alpha^\perp$ on $M_\beta$:
$H_\alpha^\perp M_\beta = M_{\beta'}$ if $\beta = \alpha \cdot \beta'$, and $0$ otherwise. -/
@[simp] theorem perpSeriesOp_HBasis_qsymMonomial (α β : List ℕ+) [Decidable (α <+: β)] :
    perpSeriesOp R (HBasis α) (qsymMonomial R β) =
      if α <+: β then qsymMonomial R (β.drop α.length) else 0 := by
  let repr : Coalgebra.Repr R (qsymMonomial R β) (Fin (β.length + 1)) :=
    ⟨univ, fun i ↦ qsymMonomial R (β.take i.val), fun i ↦ qsymMonomial R (β.drop i.val),
      (comulQSymSeries_qsymMonomial β).symm⟩
  rw [perpSeriesOp_apply_eq_sum_repr repr]
  simp only [repr, nsymQSymSeriesPairing_HBasis_qsymMonomial, ite_smul, one_smul, zero_smul]
  by_cases hpre : α <+: β
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpre h]
    obtain ⟨γ, hγ⟩ := hpre; have hlen : α.length ≤ β.length := by rw [← hγ]; simp
    rw [Finset.sum_eq_single ⟨α.length, Nat.lt_succ_of_le hlen⟩]
    · simp [show β.take α.length = α by rw [← hγ, List.take_left]]
    · intro i _ hne; by_cases h1 : α = β.take i.val
      · exfalso; apply hne; ext; have hl := congrArg List.length h1
        rw [List.length_take, min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at hl; exact hl.symm
      · simp [h1]
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpre]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : α = β.take i.val
    · exact absurd ⟨β.drop i.val, by rw [h1, List.take_append_drop]⟩ hpre
    · simp [h1]
/-- Action of $H_m^\perp$ ($m \in \mathbb{Z}$) on monomial quasisymmetric series $M_\beta$. -/
theorem perpSeriesOp_HGen_qsymMonomial (m : ℤ) (β : List ℕ+) :
    perpSeriesOp R (HGen m) (qsymMonomial R β) =
      if hm : 0 < m then
        match β with
        | [] => 0
        | b :: t => if Nat.toPNat m.toNat (by omega) = b then qsymMonomial R t else 0
      else if m = 0 then qsymMonomial R β else 0 := by
  classical
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [hm, hm.ne, not_lt.mpr hm.le]
  · simp
  · rw [HGen_of_pos hm, perpSeriesOp_HBasis_qsymMonomial, dite_eq_left hm]
    cases β with
    | nil => simp
    | cons b t =>
        by_cases h : Nat.toPNat m.toNat (by omega) = b; · simp [h]
        · have hn : ¬ [Nat.toPNat m.toNat (by omega)] <+: b :: t := fun ⟨_, hu⟩ ↦
            h (List.cons.inj hu).1
          simp [h, hn]
/-- Action of a ribbon Schur skewing operator $R_\alpha^\perp$ on $M_\beta$. -/
theorem perpSeriesOp_RBasis_qsymMonomial {S : Type*} [CommRing S] (α β : List ℕ+) :
    perpSeriesOp S (RBasis α) (qsymMonomial S β) =
      ∑ γ ∈ coarsenings α, ((-1 : S) ^ (α.length - γ.length)) •
        if γ <+: β then qsymMonomial S (β.drop γ.length) else 0 := by
  classical
  rw [RBasis_eq_sum_coarsenings]
  have hlin : ∀ s : Finset (List ℕ+), ∀ c : List ℕ+ → S,
      perpSeriesOp S (∑ γ ∈ s, c γ • HBasis γ) (qsymMonomial S β) =
        ∑ γ ∈ s, c γ • perpSeriesOp S (HBasis γ) (qsymMonomial S β) := fun s c ↦ by
    induction s using Finset.induction_on with | empty => simp | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, perpSeriesOp_add, perpSeriesOp_smul, ih]
  rw [hlin]; exact Finset.sum_congr rfl fun γ _ ↦ by rw [perpSeriesOp_HBasis_qsymMonomial]
/- Concrete non-commutativity witness for the skewing action: over any nontrivial commutative
semiring $R$, $H_2^\perp (H_1^\perp M_{[1, 2]}) = 1 \neq 0 = H_1^\perp (H_2^\perp M_{[1, 2]})$. -/
example [Nontrivial R] :
    perpSeriesOp R (HGen 2) (perpSeriesOp R (HGen 1) (qsymMonomial R [(1 : ℕ+), 2])) = 1 ∧
      perpSeriesOp R (HGen 1) (perpSeriesOp R (HGen 2) (qsymMonomial R [(1 : ℕ+), 2])) = 0 ∧
      perpSeriesOp R (HGen 2) (perpSeriesOp R (HGen 1) (qsymMonomial R [(1 : ℕ+), 2])) ≠
        perpSeriesOp R (HGen 1) (perpSeriesOp R (HGen 2) (qsymMonomial R [(1 : ℕ+), 2])) := by
  have h12 : perpSeriesOp R (HGen 2) (perpSeriesOp R (HGen 1) (qsymMonomial R [(1 : ℕ+), 2])) =
      (1 : QSymSeries R) := by
    rw [perpSeriesOp_HGen_qsymMonomial, dite_eq_left (by decide)]
    have h1 : Nat.toPNat (1 : ℤ).toNat (by omega) = (1 : ℕ+) := PNat.eq (by simp [Nat.toPNat])
    dsimp only; rw [h1, ite_eq_left rfl, perpSeriesOp_HGen_qsymMonomial, dite_eq_left (by decide)]
    have h2 : Nat.toPNat (2 : ℤ).toNat (by omega) = (2 : ℕ+) := PNat.eq (by simp [Nat.toPNat])
    dsimp only; rw [h2, ite_eq_left rfl, qsymMonomial_nil]
  have h21 : perpSeriesOp R (HGen 1) (perpSeriesOp R (HGen 2) (qsymMonomial R [(1 : ℕ+), 2])) =
      (0 : QSymSeries R) := by
    rw [perpSeriesOp_HGen_qsymMonomial, dite_eq_left (by decide)]
    have h2 : Nat.toPNat (2 : ℤ).toNat (by omega) = (2 : ℕ+) := PNat.eq (by simp [Nat.toPNat])
    dsimp only; rw [h2, ite_eq_right (by decide : (2 : ℕ+) ≠ 1), map_zero]
  exact ⟨h12, h21, by rw [h12, h21]; exact one_ne_zero⟩

end

end SkewingAction

end NSym
