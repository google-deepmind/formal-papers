module

public import PaperLib.InformationTheory.Coding.CodeTensorRank
public import PaperLib.InformationTheory.Coding.LinearizedEnd

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Gabidulin Codes, MRD Optimality, and Equivalence Theory

Over a finite field extension $E / F$ of degree $n = [E : F]$ with $q = |F|$, a generalized
Gabidulin code of parameters $(s, k)$ consists of matrix representations of linearized
endomorphisms $x \mapsto \sum_{j = 0}^{k - 1} a_j x^{q^{(s j) \bmod n}}$ ($\gcd(s, n) = 1$,
$1 \le k \le n$). We establish their definition, Frobenius-coefficient support characterization,
sharp kernel bound $\dim_F \ker(f) \le k - 1$, minimum rank distance $n - k + 1$, MRD optimality,
Kruskal tensor-rank bound, basis and extension-isomorphism invariance, trace-adjoint parameter
inversion $s \mapsto n - s \bmod n$, and a witness over $\mathbb{F}_{16} / \mathbb{F}_2$, under
standard Lean axioms.

## Main declarations

* `RankMetric.genGabidulinEval`, `RankMetric.genGabidulinEndSubmodule`,
  `RankMetric.genGabidulinCode`
* `RankMetric.genGabidulinEval_injective`, `RankMetric.mem_genGabidulinEndSubmodule_iff_frobCoeff`,
  `RankMetric.finrank_genGabidulinEndSubmodule`, `RankMetric.finrank_genGabidulinCode`,
  `RankMetric.genGabidulinCode_ne_bot`
* `RankMetric.finrank_ker_le_of_mem_genGabidulinEndSubmodule`,
  `RankMetric.exists_mem_genGabidulinEndSubmodule_finrank_ker_eq`,
  `RankMetric.minRankDist_genGabidulinCode`, `RankMetric.isMRD_genGabidulinCode`,
  `RankMetric.isSetMRD_genGabidulinCode`, `RankMetric.kruskal_codeTensorRank_genGabidulinCode`
* `RankMetric.areRectLinearEquiv_genGabidulinCode_basis`,
  `RankMetric.areRectLinearEquiv_genGabidulinCode_algEquiv`,
  `RankMetric.exists_algEquiv_of_finrank_eq`,
  `RankMetric.areRectLinearEquiv_genGabidulinCode_of_finrank_eq`,
  `RankMetric.map_traceAdj_genGabidulinEndSubmodule`,
  `RankMetric.areSquareLinearEquiv_genGabidulinCode_sub`,
  `RankMetric.codeTensorRank_genGabidulinCode_sub`
* `RankMetric.genGabidulinCode_galoisField_two_four_witness`

## References

* Daniele Bartoli, Giovanni Zini, Ferdinando Zullo, *Non-minimum tensor rank Gabidulin codes*,
  arXiv:2201.08242 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace RankMetric

/-! ### 1. Definition and Dimension of Generalized Gabidulin Codes -/

section GenGabidulinDef

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

private lemma frobPow_apply_genGab (m : ℕ) (x : E) :
    ((FiniteField.frobeniusAlgHom F E) ^ m) x = x ^ (Fintype.card F ^ m) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

/-- Evaluation of `a : Fin k → E` as the $F$-linearized endomorphism
$x \mapsto \sum_{j = 0}^{k - 1} a_j x^{q^{(s j) \bmod n}}$ ($q = |F|$, $n = [E : F]$). -/
noncomputable def genGabidulinEval (s k : ℕ) : (Fin k → E) →ₗ[F] (E →ₗ[F] E) where
  toFun a :=
    { toFun := fun x ↦
        ∑ j : Fin k, a j * x ^ (Fintype.card F ^ ((s * j.val) % Module.finrank F E))
      map_add' := fun x y ↦ by
        simp only [← frobPow_apply_genGab F E, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [← frobPow_apply_genGab F E, map_smul, Algebra.mul_smul_comm, Finset.smul_sum,
          RingHom.id_apply] }
  map_add' a₁ a₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by ext x; simp [Algebra.smul_def, mul_assoc]

variable {F E}

/-- Pointwise function equality defining `RankMetric.genGabidulinEval F E s k a`. -/
theorem genGabidulinEval_def (s k : ℕ) (a : Fin k → E) : ⇑(genGabidulinEval F E s k a) = fun x ↦
    ∑ j : Fin k, a j * x ^ (Fintype.card F ^ ((s * j.val) % Module.finrank F E)) := by rfl

/-- Evaluation formula for `RankMetric.genGabidulinEval`. -/
@[simp, grind =]
theorem genGabidulinEval_apply (s k : ℕ) (a : Fin k → E) (x : E) : genGabidulinEval F E s k a x =
    ∑ j : Fin k, a j * x ^ (Fintype.card F ^ ((s * j.val) % Module.finrank F E)) := by rfl

/-- Reducing `s` modulo `Module.finrank F E` leaves `RankMetric.genGabidulinEval` unchanged. -/
theorem genGabidulinEval_mod_eq (s k : ℕ) :
    genGabidulinEval F E (s % Module.finrank F E) k = genGabidulinEval F E s k :=
  LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by simp [Nat.mod_mul_mod]

variable (F E)

/-- The $F$-linear subspace of `E →ₗ[F] E` spanned by $(s, k)$-generalized Gabidulin linearized
polynomials over $E / F$. -/
noncomputable def genGabidulinEndSubmodule (s k : ℕ) : Submodule F (E →ₗ[F] E) :=
  LinearMap.range (genGabidulinEval F E s k)

variable {F E}

/-- Unfolding characterization of `RankMetric.genGabidulinEndSubmodule`. -/
theorem genGabidulinEndSubmodule_def (s k : ℕ) :
    genGabidulinEndSubmodule F E s k = LinearMap.range (genGabidulinEval F E s k) := by rfl

/-- Membership characterization for `RankMetric.genGabidulinEndSubmodule`. -/
@[simp, grind =]
theorem mem_genGabidulinEndSubmodule_iff {s k : ℕ} {f : E →ₗ[F] E} :
    f ∈ genGabidulinEndSubmodule F E s k ↔ ∃ a : Fin k → E, genGabidulinEval F E s k a = f := by rfl

/-- Reducing `s` modulo `Module.finrank F E` leaves `RankMetric.genGabidulinEndSubmodule`
unchanged. -/
theorem genGabidulinEndSubmodule_mod_eq (s k : ℕ) :
    genGabidulinEndSubmodule F E (s % Module.finrank F E) k = genGabidulinEndSubmodule F E s k := by
  rw [genGabidulinEndSubmodule_def, genGabidulinEndSubmodule_def, genGabidulinEval_mod_eq]

private def twistIdx {n : ℕ} (hn : 0 < n) (s k : ℕ) (j : Fin k) : Fin n :=
  ⟨(s * j.val) % n, Nat.mod_lt _ hn⟩

private lemma twistIdx_injective {n s k : ℕ} (hk : k ≤ n) (hs : Nat.Coprime s n) (hn : 0 < n) :
    Function.Injective (twistIdx hn s k) := by
  intro j₁ j₂ hij
  have hmod : (s * j₁.val) % n = (s * j₂.val) % n := congrArg Fin.val hij
  suffices hle : ∀ a b : Fin k, a.val ≤ b.val → (s * a.val) % n = (s * b.val) % n → a = b by
    rcases le_total j₁.val j₂.val with h | h
    · exact hle j₁ j₂ h hmod
    · exact (hle j₂ j₁ h hmod.symm).symm
  intro a b hab hm
  have hdvd : n ∣ s * (b.val - a.val) := by
    rw [Nat.mul_sub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left s hab)).mp hm
  have hz : b.val - a.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hs.symm.dvd_of_dvd_mul_left hdvd) (by omega)
  exact Fin.ext (by omega)

private noncomputable def twistCoeffs (hn : 0 < Module.finrank F E) (s k : ℕ)
    (a : Fin k → E) : Fin (Module.finrank F E) → E :=
  fun i ↦ ∑ j : Fin k, if twistIdx hn s k j = i then a j else 0

private lemma genGabidulinEval_eq_frobCoeffEval {s k : ℕ} (hn : 0 < Module.finrank F E)
    (a : Fin k → E) : genGabidulinEval F E s k a = frobCoeffEval F E (twistCoeffs hn s k a) := by
  classical
  ext x; rw [genGabidulinEval_apply, frobCoeffEval_apply]; simp only [twistCoeffs, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (twistIdx hn s k j)
    (fun i _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; rfl

/-- When $k \le [E : F]$ and $\gcd(s, [E : F]) = 1$, `RankMetric.genGabidulinEval F E s k` is
injective. -/
theorem genGabidulinEval_injective {s k : ℕ} (hk : k ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) : Function.Injective (genGabidulinEval F E s k) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0; intro a₁ a₂ _; exact Subsingleton.elim a₁ a₂
  · have hn : 0 < Module.finrank F E := by omega
    have hinj := twistIdx_injective hk hs hn
    intro a₁ a₂ h
    have heq : genGabidulinEval F E s k (a₁ - a₂) = 0 := by rw [map_sub, h, sub_self]
    have h0 : frobCoeffEval F E 0 = (0 : E →ₗ[F] E) := by ext x; simp
    rw [genGabidulinEval_eq_frobCoeffEval hn, ← h0] at heq
    have hc0 := frobCoeffEval_injective F E heq
    rw [← sub_eq_zero]; ext j₀
    have hval := congrFun hc0 (twistIdx hn s k j₀)
    dsimp only [twistCoeffs, Pi.zero_apply] at hval
    rwa [Finset.sum_eq_single j₀ (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hinj h) hne)
      (fun h ↦ absurd (Finset.mem_univ j₀) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hval

/-- When $k \le [E : F]$ and $\gcd(s, [E : F]) = 1$, $f \in \mathrm{End}_F(E)$ belongs to
`genGabidulinEndSubmodule F E s k` iff every Frobenius coefficient outside
`{(s * j) % n | j < k}` vanishes. -/
theorem mem_genGabidulinEndSubmodule_iff_frobCoeff [FiniteDimensional F E] {s k : ℕ}
    (hk : k ≤ Module.finrank F E) (hs : Nat.Coprime s (Module.finrank F E)) {f : E →ₗ[F] E} :
    f ∈ genGabidulinEndSubmodule F E s k ↔
      ∀ i : Fin (Module.finrank F E),
        (∀ j : Fin k, (s * j.val) % Module.finrank F E ≠ i.val) →
        (frobCoeffEquiv F E).symm f i = 0 := by
  classical
  have hn : 0 < Module.finrank F E := Module.finrank_pos
  constructor
  · rintro ⟨a, rfl⟩ i hi
    rw [genGabidulinEval_eq_frobCoeffEval hn, ← frobCoeffEquiv_apply, LinearEquiv.symm_apply_apply]
    exact Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (congrArg Fin.val heq) (hi j)
  · intro hzero
    let d := (frobCoeffEquiv F E).symm f
    refine ⟨fun j ↦ d (twistIdx hn s k j), ?_⟩
    rw [genGabidulinEval_eq_frobCoeffEval hn]
    have hinj := twistIdx_injective hk hs hn
    have hcd : twistCoeffs hn s k (fun j ↦ d (twistIdx hn s k j)) = d := by
      ext i; by_cases hex : ∃ j₀ : Fin k, twistIdx hn s k j₀ = i
      · rcases hex with ⟨j₀, hj₀⟩; dsimp only [twistCoeffs]
        rw [Finset.sum_eq_single j₀
          (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hinj (h.trans hj₀.symm)) hne)
          (fun h ↦ absurd (Finset.mem_univ j₀) h), ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h, hj₀]
      · push Not at hex; dsimp only [twistCoeffs]
        rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex j)]
        exact (hzero i fun j hj ↦ hex j (Fin.ext hj)).symm
    rw [hcd, frobCoeffEval_frobCoeffEquiv_symm]

/-- When $k \le [E : F]$ and $\gcd(s, [E : F]) = 1$,
`Module.finrank F (genGabidulinEndSubmodule F E s k) = k * Module.finrank F E`. -/
theorem finrank_genGabidulinEndSubmodule {s k : ℕ} (hk : k ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) :
    Module.finrank F (genGabidulinEndSubmodule F E s k) = k * Module.finrank F E := by
  by_cases hk0 : k = 0
  · subst hk0
    have hbot : genGabidulinEndSubmodule F E s 0 = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨a, rfl⟩; rw [Submodule.mem_bot]; ext x; simp
    rw [hbot, finrank_bot, zero_mul]
  · have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
    rw [genGabidulinEndSubmodule_def,
      LinearMap.finrank_range_of_inj (genGabidulinEval_injective hk hs),
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]

section MatrixCode

variable (F E) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)

/-- The generalized Gabidulin matrix code $\mathcal{G}_{s,k}(b) \le M_{\iota \times \iota}(F)$,
the image of `RankMetric.genGabidulinEndSubmodule F E s k` under `LinearMap.toMatrix b b`. -/
noncomputable def genGabidulinCode (s k : ℕ) : Submodule F (Matrix ι ι F) :=
  (genGabidulinEndSubmodule F E s k).map (LinearMap.toMatrix b b).toLinearMap

variable {F E b}

/-- Unfolding characterization of `RankMetric.genGabidulinCode`. -/
theorem genGabidulinCode_def (s k : ℕ) : genGabidulinCode F E b s k =
    (genGabidulinEndSubmodule F E s k).map (LinearMap.toMatrix b b).toLinearMap := by rfl

/-- Membership characterization for `RankMetric.genGabidulinCode`. -/
@[simp, grind =]
theorem mem_genGabidulinCode_iff {s k : ℕ} {A : Matrix ι ι F} : A ∈ genGabidulinCode F E b s k ↔
    ∃ f ∈ genGabidulinEndSubmodule F E s k, LinearMap.toMatrix b b f = A := by rfl

/-- Reducing `s` modulo `Module.finrank F E` leaves `RankMetric.genGabidulinCode` unchanged. -/
theorem genGabidulinCode_mod_eq (s k : ℕ) :
    genGabidulinCode F E b (s % Module.finrank F E) k = genGabidulinCode F E b s k := by
  rw [genGabidulinCode_def, genGabidulinCode_def, genGabidulinEndSubmodule_mod_eq]

/-- When $k \le [E : F]$ and $\gcd(s, [E : F]) = 1$,
`Module.finrank F (genGabidulinCode F E b s k) = k * Module.finrank F E`. -/
theorem finrank_genGabidulinCode {s k : ℕ} (hk : k ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) :
    Module.finrank F (genGabidulinCode F E b s k) = k * Module.finrank F E := by
  rw [genGabidulinCode_def, LinearEquiv.finrank_map_eq, finrank_genGabidulinEndSubmodule hk hs]

/-- When $1 \le k \le [E : F]$ and $\gcd(s, [E : F]) = 1$, `genGabidulinCode F E b s k ≠ ⊥`. -/
theorem genGabidulinCode_ne_bot {s k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) : genGabidulinCode F E b s k ≠ ⊥ := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have hpos : 0 < Module.finrank F (genGabidulinCode F E b s k) := by
    rw [finrank_genGabidulinCode hkn hs]; exact Nat.mul_pos hk1 Module.finrank_pos
  intro hbot; rw [hbot, finrank_bot] at hpos; omega

end MatrixCode

end GenGabidulinDef

/-! ### 2. Kernel Dimension Bound, Minimum Rank Distance, and MRD Property -/

section KernelAndMRD

private lemma frobPow_finrank_eq_one (F E : Type*) [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] :
    (FiniteField.frobeniusAlgHom F E) ^ Module.finrank F E = 1 := by
  have : Finite F := Finite.of_fintype F; have : Finite E := Module.finite_of_finite F
  rw [← FiniteField.orderOf_frobeniusAlgHom (K := F) (L := E), pow_orderOf_eq_one]

private lemma frobPow_mod (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (m : ℕ) : (FiniteField.frobeniusAlgHom F E) ^ m =
    (FiniteField.frobeniusAlgHom F E) ^ (m % Module.finrank F E) := by
  conv_lhs => rw [← Nat.div_add_mod m (Module.finrank F E), pow_add, pow_mul,
    frobPow_finrank_eq_one F E, one_pow, one_mul]

private lemma genGabidulinEval_eq_sum_sigma {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] (s m : ℕ) (a : Fin m → E) (x : E) :
    genGabidulinEval F E s m a x =
      ∑ j : Fin m, a j * (((FiniteField.frobeniusAlgHom F E) ^ s) ^ j.val) x := by
  rw [genGabidulinEval_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, frobPow_mod, frobPow_apply_genGab]

private lemma mem_range_algebraMap_of_sigma_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {s : ℕ}
    (hs : Nat.Coprime s (Module.finrank F E)) {y : E}
    (hy : ((FiniteField.frobeniusAlgHom F E) ^ s) y = y) : y ∈ Set.range (algebraMap F E) := by
  have : Finite F := Finite.of_fintype F
  let σ : E →ₐ[F] E := (FiniteField.frobeniusAlgHom F E) ^ s
  have hpow : ∀ t : ℕ, (σ ^ t) y = y := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', AlgHom.mul_apply]; dsimp only [σ] at ih ⊢; rw [ih, hy]
  have hfrob : FiniteField.frobeniusAlgHom F E y = y := by
    by_cases hn1 : Module.finrank F E = 1
    · have h1 := frobPow_finrank_eq_one F E; rw [hn1, pow_one] at h1; rw [h1, AlgHom.one_apply]
    · have hn : 0 < Module.finrank F E := Module.finrank_pos
      have : NeZero (Module.finrank F E) := ⟨hn.ne'⟩
      have : Fact (1 < Module.finrank F E) := ⟨by omega⟩
      let u := ZMod.unitOfCoprime s hs
      let t := (u⁻¹ : (ZMod (Module.finrank F E))ˣ).val.val
      have hst : ((s * t : ℕ) : ZMod (Module.finrank F E)) = 1 := by
        push_cast; rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime s hs]; exact Units.mul_inv u
      have hmod1 : (s * t) % Module.finrank F E = 1 := by
        have h := congrArg ZMod.val hst; rwa [ZMod.val_natCast, ZMod.val_one] at h
      have ht := hpow t; dsimp only [σ] at ht
      rwa [← pow_mul, frobPow_mod, hmod1, pow_one] at ht
  have hyq : y ∈ IntermediateField.frobeniusPow F E 1 := by
    rw [IntermediateField.mem_frobeniusPow, pow_one, Nat.card_eq_fintype_card,
      ← FiniteField.frobeniusAlgHom_apply F E y, hfrob]
  rwa [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hyq

private lemma finrank_ker_comp_le {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (g Δ : M →ₗ[F] M) : Module.finrank F (LinearMap.ker (g.comp Δ)) ≤
    Module.finrank F (LinearMap.ker Δ) + Module.finrank F (LinearMap.ker g) := by
  let φ : LinearMap.ker (g.comp Δ) →ₗ[F] LinearMap.ker g :=
    { toFun := fun x ↦ ⟨Δ x.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hnull := LinearMap.finrank_range_add_finrank_ker φ
  have h1 : Module.finrank F (LinearMap.range φ) ≤ Module.finrank F (LinearMap.ker g) :=
    Submodule.finrank_le _
  let ψ : LinearMap.ker φ →ₗ[F] LinearMap.ker Δ :=
    { toFun := fun x ↦
        ⟨x.val.val, LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp x.property))⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  have h2 := LinearMap.finrank_le_finrank_of_injective (f := ψ) fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker Δ ↦ (z : M)) hxy))
  omega

private lemma sigma_pow_sub_eq_sum {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] E) (k : ℕ) (y : E) :
    (σ ^ k) y - y = ∑ r ∈ Finset.range k, (σ ^ r) (σ y - y) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih, map_sub, ← AlgHom.mul_apply, ← pow_succ]; ring

private lemma finrank_ker_genGabidulinEval_le {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {s m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) (a : Fin m → E) (ha : a ≠ 0) :
    Module.finrank F (LinearMap.ker (genGabidulinEval F E s m a)) ≤ m - 1 := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  let σ : E →ₐ[F] E := (FiniteField.frobeniusAlgHom F E) ^ s
  let σEquiv : E ≃ₗ[F] E := LinearEquiv.ofBijective σ.toLinearMap
    ⟨σ.injective, LinearMap.injective_iff_surjective.mp σ.injective⟩
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by fin_cases i; exact h0)
      have hker : LinearMap.ker (genGabidulinEval F E s 1 a) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x hx
        rw [LinearMap.mem_ker, genGabidulinEval_eq_sum_sigma] at hx
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_zero, pow_zero,
          AlgHom.one_apply, Finset.sum_singleton] at hx
        exact (mul_eq_zero.mp hx).resolve_left ha0
      rw [hker, finrank_bot]
    · have ih_m := ih hmpos (by omega)
      by_cases hlast : a (Fin.last m) = 0
      · let a' : Fin m → E := Fin.init a
        have ha' : a' ≠ 0 := fun h0 ↦ ha (funext fun j ↦ Fin.lastCases hlast (congrFun h0) j)
        have hfeq : genGabidulinEval F E s (m + 1) a = genGabidulinEval F E s m a' := by
          ext x; rw [genGabidulinEval_apply, genGabidulinEval_apply, Fin.sum_univ_castSucc]
          simp [a', hlast, Fin.init]
        rw [hfeq]; exact (ih_m a' ha').trans (by omega)
      · by_cases hzero : a 0 = 0
        · let a' : Fin m → E := Fin.tail a
          have ha' : a' ≠ 0 := fun h0 ↦ ha (funext fun j ↦ Fin.cases hzero (congrFun h0) j)
          have hfeq : genGabidulinEval F E s (m + 1) a =
              (genGabidulinEval F E s m a').comp σEquiv.toLinearMap := by
            ext x; rw [genGabidulinEval_eq_sum_sigma, LinearMap.comp_apply,
              genGabidulinEval_eq_sum_sigma,
              Fin.sum_univ_succ]
            simp only [Fin.val_zero, pow_zero, AlgHom.one_apply, hzero, zero_mul, zero_add,
              Fin.val_succ, pow_succ]; rfl
          have hker_eq : LinearMap.ker (genGabidulinEval F E s (m + 1) a) =
              (LinearMap.ker (genGabidulinEval F E s m a')).map σEquiv.symm.toLinearMap := by
            rw [hfeq]; ext x
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              Submodule.mem_map]
            exact ⟨fun hx ↦ ⟨σEquiv x, hx, σEquiv.symm_apply_apply x⟩,
              fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa [σEquiv] using hy⟩
          rw [hker_eq, LinearEquiv.finrank_map_eq]; exact (ih_m a' ha').trans (by omega)
        · by_cases hkerbot : LinearMap.ker (genGabidulinEval F E s (m + 1) a) = ⊥
          · rw [hkerbot, finrank_bot]; exact Nat.zero_le _
          · obtain ⟨v, hvmem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerbot
            have hfv : genGabidulinEval F E s (m + 1) a v = 0 := LinearMap.mem_ker.mp hvmem
            let Δ : E →ₗ[F] E := (σ.toLinearMap - LinearMap.id).comp (LinearMap.mul F E v⁻¹)
            have hkerΔ : LinearMap.ker Δ = F ∙ v := by
              ext x; change σ (v⁻¹ * x) - v⁻¹ * x = 0 ↔ x ∈ F ∙ v
              rw [sub_eq_zero, Submodule.mem_span_singleton]
              refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
              · obtain ⟨r, hr⟩ := mem_range_algebraMap_of_sigma_eq hs hx
                exact ⟨r, by rw [Algebra.smul_def, mul_comm, hr, mul_inv_cancel_left₀ hv0]⟩
              · rw [← hr, Algebra.smul_def, mul_left_comm, inv_mul_cancel₀ hv0, mul_one,
                  AlgHom.commutes]
            have hfinΔ : Module.finrank F (LinearMap.ker Δ) = 1 := by
              rw [hkerΔ, finrank_span_singleton hv0]
            let b : Fin (m + 1) → E := fun j ↦ a j * (σ ^ j.val) v
            have hbsum : ∑ j : Fin (m + 1), b j = 0 := by rw [← hfv, genGabidulinEval_eq_sum_sigma]
            let c : Fin m → E := fun r ↦ ∑ j : Fin (m + 1), if r.val < j.val then b j else 0
            have hcomp : genGabidulinEval F E s (m + 1) a =
              (genGabidulinEval F E s m c).comp Δ := by
              ext x; change genGabidulinEval F E s (m + 1) a x =
                genGabidulinEval F E s m c (σ (v⁻¹ * x) - v⁻¹ * x)
              set y : E := v⁻¹ * x
              conv_lhs => rw [← mul_inv_cancel_left₀ hv0 x, genGabidulinEval_eq_sum_sigma]
              have h1 : ∑ j : Fin (m + 1), a j * (σ ^ j.val) (v * y) =
                  ∑ j : Fin (m + 1), b j * ((σ ^ j.val) y - y) := by
                have hz : ∑ j : Fin (m + 1), b j * y = 0 := by
                  rw [← Finset.sum_mul, hbsum, zero_mul]
                rw [← sub_zero (∑ j, a j * (σ ^ j.val) (v * y)), ← hz, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, ← mul_assoc, ← mul_sub]
              have h2 : ∀ j : Fin (m + 1), (σ ^ j.val) y - y =
                  ∑ r : Fin m, if r.val < j.val then (σ ^ r.val) (σ y - y) else 0 := fun j ↦ by
                rw [sigma_pow_sub_eq_sum σ j.val y, Fin.sum_univ_eq_sum_range
                  (fun r ↦ if r < j.val then (σ ^ r) (σ y - y) else 0), ← Finset.sum_filter]
                congr 1; ext r; simp only [Finset.mem_range, Finset.mem_filter]
                have := j.isLt; omega
              rw [h1]; simp_rw [h2, Finset.mul_sum]
              rw [Finset.sum_comm, genGabidulinEval_eq_sum_sigma]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hite : ∀ j : Fin (m + 1),
                  b j * (if r.val < j.val then (σ ^ r.val) (σ y - y) else 0) =
                  (if r.val < j.val then b j else 0) * (σ ^ r.val) (σ y - y) := fun j ↦ by
                split_ifs <;> simp
              simp_rw [hite, ← Finset.sum_mul]; rfl
            have hcne : c ⟨m - 1, Nat.sub_lt hmpos zero_lt_one⟩ ≠ 0 := by
              have hceval : c ⟨m - 1, Nat.sub_lt hmpos zero_lt_one⟩ = b (Fin.last m) := by
                dsimp only [c]; rw [Finset.sum_eq_single (Fin.last m)]
                · exact ite_eq_left_iff.mpr fun h ↦ absurd (by
                    change m - 1 < (Fin.last m).val; rw [Fin.val_last]; omega) h
                · intro j _ hne; exact ite_eq_right_iff.mpr fun hlt ↦
                    absurd (Fin.ext (by
                      have := j.isLt; have : m - 1 < j.val := hlt; rw [Fin.val_last]; omega)) hne
                · intro hmem; exact absurd (Finset.mem_univ (Fin.last m)) hmem
              rw [hceval]
              exact mul_ne_zero hlast ((map_ne_zero_iff (σ ^ m) (σ ^ m).injective).mpr hv0)
            have hker_g := ih_m c (fun h0 ↦ hcne (congrFun h0 _))
            have hcomp_le := finrank_ker_comp_le (genGabidulinEval F E s m c) Δ
            rw [← hcomp, hfinΔ] at hcomp_le; omega

/-- For $1 \le k \le [E : F]$ and $\gcd(s, [E : F]) = 1$, every nonzero endomorphism
$f \in \mathrm{genGabidulinEndSubmodule}(F, E, s, k)$ satisfies $\dim_F \ker(f) \le k - 1$. -/
theorem finrank_ker_le_of_mem_genGabidulinEndSubmodule {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {s k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) {f : E →ₗ[F] E}
    (hf : f ∈ genGabidulinEndSubmodule F E s k) (hf0 : f ≠ 0) :
    Module.finrank F (LinearMap.ker f) ≤ k - 1 := by
  obtain ⟨a, rfl⟩ := mem_genGabidulinEndSubmodule_iff.mp hf
  exact finrank_ker_genGabidulinEval_le hk1 hkn hs a (fun h0 ↦ hf0 (by rw [h0, map_zero]))

/-- For $1 \le k \le [E : F]$ and $\gcd(s, [E : F]) = 1$, there exists a nonzero endomorphism
$f \in \mathrm{genGabidulinEndSubmodule}(F, E, s, k)$ attaining $\dim_F \ker(f) = k - 1$. -/
theorem exists_mem_genGabidulinEndSubmodule_finrank_ker_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {s k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) :
    ∃ f ∈ genGabidulinEndSubmodule F E s k, f ≠ 0 ∧ Module.finrank F (LinearMap.ker f) = k - 1 := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  let σ : E →ₐ[F] E := (FiniteField.frobeniusAlgHom F E) ^ s
  have hbuild : ∀ r : ℕ, r + 1 ≤ Module.finrank F E →
      ∃ a : Fin (r + 1) → E, a (Fin.last r) ≠ 0 ∧
        Module.finrank F (LinearMap.ker (genGabidulinEval F E s (r + 1) a)) = r := by
    intro r; induction r with
    | zero =>
      intro _; refine ⟨fun _ ↦ 1, one_ne_zero, ?_⟩
      have hid : genGabidulinEval F E s 1 (fun _ ↦ (1 : E)) = LinearMap.id := by
        ext x; rw [genGabidulinEval_eq_sum_sigma]; simp
      rw [hid, LinearMap.ker_id, finrank_bot]
    | succ r ih =>
      intro hrn; obtain ⟨a, halast, hker⟩ := ih (by omega)
      set f := genGabidulinEval F E s (r + 1) a
      have hk_ne_top : LinearMap.ker f ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hker; omega
      obtain ⟨v, hvnot⟩ : ∃ v : E, v ∉ LinearMap.ker f := by
        by_contra! hall; exact hk_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      have hfv : f v ≠ 0 := fun h0 ↦ hvnot (LinearMap.mem_ker.mpr h0)
      have hv0 : v ≠ 0 := fun h0 ↦ hfv (by rw [h0, map_zero])
      let c : E := σ (f v) / f v
      let a' : Fin (r + 2) → E :=
        Fin.cons 0 (fun i : Fin (r + 1) ↦ σ (a i)) - Fin.snoc (fun i : Fin (r + 1) ↦ c * a i) 0
      have ha'last : a' (Fin.last (r + 1)) ≠ 0 := by
        dsimp only [a']
        rw [Pi.sub_apply, ← Fin.succ_last r, Fin.cons_succ, Fin.succ_last, Fin.snoc_last, sub_zero]
        exact (map_ne_zero_iff σ σ.injective).mpr halast
      have hf'eq : ∀ x : E, genGabidulinEval F E s (r + 2) a' x = σ (f x) - c * f x := fun x ↦ by
        have h1 : genGabidulinEval F E s (r + 2) (Fin.cons 0 fun i ↦ σ (a i)) x = σ (f x) := by
          rw [genGabidulinEval_eq_sum_sigma, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.val_zero, pow_zero, AlgHom.one_apply, zero_mul, zero_add,
            Fin.cons_succ, Fin.val_succ]
          rw [genGabidulinEval_eq_sum_sigma, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, pow_succ', AlgHom.mul_apply]
        have h2 : genGabidulinEval F E s (r + 2) (Fin.snoc (fun i ↦ c * a i) 0) x = c * f x := by
          rw [genGabidulinEval_eq_sum_sigma, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, zero_mul, add_zero]
          rw [genGabidulinEval_eq_sum_sigma, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]
        dsimp only [a']; rw [map_sub, LinearMap.sub_apply, h1, h2]
      set f' := genGabidulinEval F E s (r + 2) a'
      have hle := finrank_ker_genGabidulinEval_le (by omega) hrn hs a'
        (fun h ↦ ha'last (congrFun h _))
      have hker_le : LinearMap.ker f ≤ LinearMap.ker f' := fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢; rw [hf'eq, hx, map_zero, mul_zero, sub_zero]
      have hv_ker : F ∙ v ≤ LinearMap.ker f' := by
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hf'eq]
        dsimp only [c]; rw [div_mul_cancel₀ _ hfv, sub_self]
      have hinf : LinearMap.ker f ⊓ (F ∙ v) = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro x ⟨hx1, hx2⟩
        obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hx2
        by_cases hα : α = 0
        · simp [hα]
        · exact absurd (by simpa [inv_smul_smul₀ hα] using (LinearMap.ker f).smul_mem α⁻¹ hx1)
            hvnot
      have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (F ∙ v)
      rw [hker, finrank_span_singleton hv0, hinf, finrank_bot, add_zero] at hsup_dim
      have hge : r + 1 ≤ Module.finrank F (LinearMap.ker f') := by
        rw [← hsup_dim]; exact Submodule.finrank_mono (sup_le hker_le hv_ker)
      exact ⟨a', ha'last, le_antisymm hle hge⟩
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨a, halast, hker⟩ := hbuild k' hkn
    refine ⟨genGabidulinEval F E s (k' + 1) a, ⟨a, rfl⟩, ?_, hker⟩
    exact fun hf0 ↦
      halast (congrFun (genGabidulinEval_injective hkn hs (hf0.trans (map_zero _).symm)) _)

/-- The minimum rank distance of `RankMetric.genGabidulinCode F E b s k` is
`Module.finrank F E - k + 1` whenever $1 \le k \le [E : F]$ and $\gcd(s, [E : F]) = 1$. -/
theorem minRankDist_genGabidulinCode {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank F E) (hs : Nat.Coprime s (Module.finrank F E)) :
    minRankDist (genGabidulinCode F E b s k : Set (Matrix ι ι F)) = Module.finrank F E - k + 1 := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have hne : genGabidulinCode F E b s k ≠ ⊥ := genGabidulinCode_ne_bot hk1 hkn hs
  apply le_antisymm
  · obtain ⟨f, hfmem, hf0, hker⟩ :=
      exists_mem_genGabidulinEndSubmodule_finrank_ker_eq (F := F) (E := E) hk1 hkn hs
    have hle := minRankDist_le_rank_of_mem (mem_genGabidulinCode_iff.mpr ⟨f, hfmem, rfl⟩)
      ((LinearEquiv.map_ne_zero_iff (LinearMap.toMatrix b b)).mpr hf0)
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.rank_toMatrix] at hle; omega
  · obtain ⟨A, hAmem, hAne, hArank⟩ := exists_mem_ne_zero_rank_eq_minRankDist hne
    obtain ⟨f, hfmem, rfl⟩ := mem_genGabidulinCode_iff.mp hAmem
    have hker := finrank_ker_le_of_mem_genGabidulinEndSubmodule hk1 hkn hs hfmem
      (fun h0 ↦ hAne (by rw [h0, map_zero]))
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    rw [← hArank, LinearMap.rank_toMatrix]; omega

/-- When $1 \le k \le [E : F]$ and $\gcd(s, [E : F]) = 1$,
`RankMetric.genGabidulinCode F E b s k` is a linear MRD code. -/
theorem isMRD_genGabidulinCode {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank F E) (hs : Nat.Coprime s (Module.finrank F E)) :
    IsMRD (genGabidulinCode F E b s k) := by
  have hcard : Fintype.card ι = Module.finrank F E := (Module.finrank_eq_card_basis b).symm
  rw [isMRD_iff, hcard, minRankDist_genGabidulinCode b hk1 hkn hs,
    finrank_genGabidulinCode hkn hs, max_self, min_self]
  refine ⟨genGabidulinCode_ne_bot hk1 hkn hs, ?_⟩
  rw [show Module.finrank F E - (Module.finrank F E - k + 1) + 1 = k by omega, mul_comm]

/-- When $1 \le k \le [E : F]$ and $\gcd(s, [E : F]) = 1$, the matrix set of
`RankMetric.genGabidulinCode F E b s k` is an MRD code. -/
theorem isSetMRD_genGabidulinCode {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank F E) (hs : Nat.Coprime s (Module.finrank F E)) :
    IsSetMRD (genGabidulinCode F E b s k : Set (Matrix ι ι F)) :=
  (isMRD_iff_isSetMRD _).mp (isMRD_genGabidulinCode b hk1 hkn hs)

/-- Kruskal lower bound on `codeTensorRank (genGabidulinCode F E b s k)`. -/
theorem kruskal_codeTensorRank_genGabidulinCode {F : Type*} [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    {s k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F E)
    (hs : Nat.Coprime s (Module.finrank F E)) : k * Module.finrank F E + (Module.finrank F E - k) ≤
    codeTensorRank (genGabidulinCode F E b s k) := by
  have h := kruskal_codeTensorRank_bound (genGabidulinCode_ne_bot (b := b) hk1 hkn hs)
  rw [finrank_genGabidulinCode hkn hs, minRankDist_genGabidulinCode b hk1 hkn hs] at h; omega

end KernelAndMRD

/-! ### 3. Equivalences of Generalized Gabidulin Codes -/

section Equivalences

open Polynomial

/-- Changing the $F$-basis of $E$ produces a rectangularly linearly equivalent generalized
Gabidulin matrix code. -/
theorem areRectLinearEquiv_genGabidulinCode_basis {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι F E) (s k : ℕ) :
    AreRectLinearEquiv (genGabidulinCode F E b₁ s k) (genGabidulinCode F E b₂ s k) := by
  let P : Matrix ι ι F := b₂.toMatrix b₁; let Q : Matrix ι ι F := b₁.toMatrix b₂
  have hPbij : Function.Bijective P.mulVecLin := bijective_mulVecLin_iff_isUnit.mpr
    ⟨⟨P, Q, b₂.toMatrix_mul_toMatrix_flip b₁, b₁.toMatrix_mul_toMatrix_flip b₂⟩, rfl⟩
  have hQbij : Function.Bijective Q.mulVecLin := bijective_mulVecLin_iff_isUnit.mpr
    ⟨⟨Q, P, b₁.toMatrix_mul_toMatrix_flip b₂, b₂.toMatrix_mul_toMatrix_flip b₁⟩, rfl⟩
  refine areRectLinearEquiv_iff.mpr ⟨P, Q, hPbij, hQbij, ?_⟩
  rw [genGabidulinCode_def, genGabidulinCode_def, ← Submodule.map_comp]; congr 1
  refine LinearMap.ext fun f ↦ Matrix.ext fun i j ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, matrixBimulLinearMap_apply]
  dsimp only [P, Q]
  rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b₁ b₂,
    ← LinearMap.toMatrix_id_eq_basis_toMatrix b₂ b₁, ← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.id_comp]

/-- Any $F$-algebra isomorphism `e : E₁ ≃ₐ[F] E₂` induces a rectangular linear equivalence between
generalized Gabidulin codes over $E_1$ and $E_2$ in arbitrary bases `b₁`, `b₂`. -/
theorem areRectLinearEquiv_genGabidulinCode_algEquiv {F E₁ E₂ ι : Type*} [Field F] [Fintype F]
    [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂] [Fintype ι] [DecidableEq ι]
    (e : E₁ ≃ₐ[F] E₂) (b₁ : Module.Basis ι F E₁) (b₂ : Module.Basis ι F E₂) (s k : ℕ) :
    AreRectLinearEquiv (genGabidulinCode F E₁ b₁ s k) (genGabidulinCode F E₂ b₂ s k) := by
  let b₂' : Module.Basis ι F E₂ := b₁.map e.toLinearEquiv
  have hdim : Module.finrank F E₁ = Module.finrank F E₂ := e.toLinearEquiv.finrank_eq
  have hconj : ∀ a : Fin k → E₁,
      e.toLinearEquiv.conj (genGabidulinEval F E₁ s k a) = genGabidulinEval F E₂ s k (e ∘ a) := by
    intro a; ext x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      AlgEquiv.toLinearEquiv_apply, genGabidulinEval_apply, map_sum, hdim, Function.comp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, map_pow, show (e.toLinearEquiv.symm x) = e.symm x from rfl, e.apply_symm_apply]
  have hsub : (genGabidulinEndSubmodule F E₁ s k).map e.toLinearEquiv.conj.toLinearMap =
      genGabidulinEndSubmodule F E₂ s k := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨e ∘ a, (hconj a).symm⟩
    · rintro _ ⟨a, rfl⟩
      refine ⟨genGabidulinEval F E₁ s k (e.symm ∘ a), ⟨_, rfl⟩, ?_⟩
      change e.toLinearEquiv.conj (genGabidulinEval F E₁ s k (e.symm ∘ a)) = _
      rw [hconj]; congr 1; ext j; simp
  have hcode : genGabidulinCode F E₁ b₁ s k = genGabidulinCode F E₂ b₂' s k := by
    rw [genGabidulinCode_def, genGabidulinCode_def, ← hsub, ← Submodule.map_comp]
    congr 1; refine LinearMap.ext fun f ↦ Matrix.ext fun i j ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.toMatrix_apply,
      LinearEquiv.conj_apply]
    dsimp only [b₂']; rw [Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.map_apply]
    simp
  rw [hcode]; exact areRectLinearEquiv_genGabidulinCode_basis b₂' b₂ s k

private lemma isSplittingField_X_pow_card_pow_finrank_sub_X (F E : Type*) [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] :
    Polynomial.IsSplittingField F E (X ^ (Fintype.card F ^ Module.finrank F E) - X) := by
  have : Finite F := Finite.of_fintype F; have : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E := Module.card_eq_pow_finrank
  have hq1 : 1 < Fintype.card E := Fintype.one_lt_card
  have hneF : (X ^ (Fintype.card F ^ Module.finrank F E) - X : F[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (hcard ▸ hq1)
  refine ⟨?_, ?_⟩
  · have hmap : (X ^ (Fintype.card F ^ Module.finrank F E) - X : F[X]).map (algebraMap F E) =
        X ^ Fintype.card E - X := by simp [hcard]
    rw [hmap, Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X]
    have hlt : (X : E[X]).natDegree < (X ^ Fintype.card E : E[X]).natDegree := by simpa using hq1
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow,
      Finset.card_val, Finset.card_univ]
  · rw [eq_top_iff]; intro x _; apply Algebra.subset_adjoin
    rw [Polynomial.mem_rootSet_of_ne hneF, Polynomial.aeval_def, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, ← hcard, FiniteField.pow_card, sub_self]

/-- Any two finite field extensions $E_1, E_2$ of the same degree over a finite field $F$ are
isomorphic as $F$-algebras. -/
theorem exists_algEquiv_of_finrank_eq {F E₁ E₂ : Type*} [Field F] [Finite F]
    [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂] [FiniteDimensional F E₁]
    [FiniteDimensional F E₂] (h : Module.finrank F E₁ = Module.finrank F E₂) :
    Nonempty (E₁ ≃ₐ[F] E₂) := by
  let _ : Fintype F := Fintype.ofFinite F
  let p : F[X] := X ^ (Fintype.card F ^ Module.finrank F E₁) - X
  have h1 := isSplittingField_X_pow_card_pow_finrank_sub_X F E₁
  have h2 : Polynomial.IsSplittingField F E₂ p := by
    dsimp only [p]; rw [h]; exact isSplittingField_X_pow_card_pow_finrank_sub_X F E₂
  exact ⟨(@Polynomial.IsSplittingField.algEquiv F E₁ _ _ _ p h1).trans
    (@Polynomial.IsSplittingField.algEquiv F E₂ _ _ _ p h2).symm⟩

/-- Generalized Gabidulin matrix codes over any two finite extensions $E_1, E_2$ of $F$ with equal
degree $[E_1 : F] = [E_2 : F]$ and arbitrary bases `b₁`, `b₂` are rectangularly linearly
equivalent. -/
theorem areRectLinearEquiv_genGabidulinCode_of_finrank_eq {F E₁ E₂ ι : Type*} [Field F] [Fintype F]
    [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂] [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι F E₁) (b₂ : Module.Basis ι F E₂)
    (h : Module.finrank F E₁ = Module.finrank F E₂) (s k : ℕ) :
    AreRectLinearEquiv (genGabidulinCode F E₁ b₁ s k) (genGabidulinCode F E₂ b₂ s k) := by
  have : FiniteDimensional F E₁ := Module.Finite.of_basis b₁
  have : FiniteDimensional F E₂ := Module.Finite.of_basis b₂
  obtain ⟨e⟩ := exists_algEquiv_of_finrank_eq h
  exact areRectLinearEquiv_genGabidulinCode_algEquiv e b₁ b₂ s k

private lemma mod_mul_sub_eq_iff {n : ℕ} (hn : 0 < n) (s i j : ℕ) (hi : i < n) :
    (s * j) % n = (n - i) % n ↔ ((n - s % n) * j) % n = i := by
  have : NeZero n := ⟨hn.ne'⟩
  have hmz (u v : ℕ) : u % n = v % n ↔ (u : ZMod n) = (v : ZMod n) :=
    ⟨fun h ↦ by rw [← ZMod.natCast_mod, ← ZMod.natCast_mod v, h],
      fun h ↦ by simpa [ZMod.val_natCast] using congrArg ZMod.val h⟩
  have h1 : (s * j) % n = (n - i) % n ↔ ((s * j : ℕ) : ZMod n) = ((n - i : ℕ) : ZMod n) :=
    hmz _ _
  have h2 : ((n - s % n) * j) % n = i ↔ (((n - s % n) * j : ℕ) : ZMod n) = (i : ZMod n) := by
    refine ⟨fun h ↦ by rw [← ZMod.natCast_mod, h], fun h ↦ ?_⟩
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi] using congrArg ZMod.val h
  rw [h1, h2]
  push_cast
  rw [Nat.cast_sub (Nat.mod_lt s hn).le, Nat.cast_sub hi.le, ZMod.natCast_self, zero_sub,
    zero_sub, ZMod.natCast_mod, neg_mul, neg_eq_iff_eq_neg]

private lemma traceAdj_genGabidulinEval {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (s k : ℕ) (a : Fin k → E) :
    traceAdj F E (genGabidulinEval F E s k a) =
      genGabidulinEval F E (Module.finrank F E - s % Module.finrank F E) k
        (fun j ↦ a j ^ (Fintype.card F ^ (((Module.finrank F E - s % Module.finrank F E) *
          j.val) % Module.finrank F E))) := by
  classical
  have : Finite F := Finite.of_fintype F
  have hn : 0 < Module.finrank F E := Module.finrank_pos
  let s' : ℕ := Module.finrank F E - s % Module.finrank F E
  let a' : Fin k → E := fun j ↦ a j ^ (Fintype.card F ^ ((s' * j.val) % Module.finrank F E))
  rw [genGabidulinEval_eq_frobCoeffEval hn a, genGabidulinEval_eq_frobCoeffEval hn a']
  apply (frobCoeffEquiv F E).symm.injective; ext i
  rw [frobCoeffEquiv_symm_traceAdj, ← frobCoeffEquiv_apply, LinearEquiv.symm_apply_apply]
  dsimp only [twistCoeffs, a']; rw [← frobPow_apply_genGab, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : twistIdx hn s k j =
      ⟨(Module.finrank F E - i.val) % Module.finrank F E, Nat.mod_lt _ hn⟩ ↔
      twistIdx hn s' k j = i := by
    simp only [twistIdx, Fin.ext_iff]; exact mod_mul_sub_eq_iff hn s i.val j.val i.isLt
  rw [apply_ite (FiniteField.frobeniusAlgHom F E ^ i.val), map_zero]
  refine ite_congr (propext hiff) (fun hR ↦ ?_) (fun _ ↦ rfl)
  have hRval : (s' * j.val) % Module.finrank F E = i.val := congrArg Fin.val hR
  rw [hRval, frobPow_apply_genGab]

/-- `RankMetric.traceAdj F E` maps `RankMetric.genGabidulinEndSubmodule F E s k` onto
`RankMetric.genGabidulinEndSubmodule F E (Module.finrank F E - s % Module.finrank F E) k`. -/
theorem map_traceAdj_genGabidulinEndSubmodule {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] (s k : ℕ) :
    (genGabidulinEndSubmodule F E s k).map (traceAdj F E) =
      genGabidulinEndSubmodule F E (Module.finrank F E - s % Module.finrank F E) k := by
  have : Finite F := Finite.of_fintype F
  have hle : ∀ s' : ℕ, (genGabidulinEndSubmodule F E s' k).map (traceAdj F E) ≤
      genGabidulinEndSubmodule F E (Module.finrank F E - s' % Module.finrank F E) k := by
    rintro s' _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (traceAdj_genGabidulinEval s' k a).symm⟩
  refine le_antisymm (hle s) ?_
  let s' := Module.finrank F E - s % Module.finrank F E
  have hle2 := hle s'
  have hsub_mod : (Module.finrank F E - s' % Module.finrank F E) % Module.finrank F E =
      s % Module.finrank F E := by
    dsimp only [s']; by_cases hs0 : s % Module.finrank F E = 0
    · simp [hs0]
    · have hs_lt := Nat.mod_lt s (Module.finrank_pos (R := F) (M := E))
      have hs'_lt : Module.finrank F E - s % Module.finrank F E < Module.finrank F E := by omega
      rw [Nat.mod_eq_of_lt hs'_lt, Nat.sub_sub_self hs_lt.le, Nat.mod_eq_of_lt hs_lt]
  have hmod_eq : genGabidulinEndSubmodule F E (Module.finrank F E - s' % Module.finrank F E) k =
      genGabidulinEndSubmodule F E s k := by
    rw [← genGabidulinEndSubmodule_mod_eq, hsub_mod, genGabidulinEndSubmodule_mod_eq]
  rw [hmod_eq] at hle2
  intro f hf; exact ⟨traceAdj F E f, hle2 ⟨f, hf, rfl⟩, traceAdj_traceAdj f⟩

/-- Generalized Gabidulin codes with twist parameters `s` and
`Module.finrank F E - s % Module.finrank F E` are square linearly equivalent. -/
theorem areSquareLinearEquiv_genGabidulinCode_sub {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s k : ℕ) :
    AreSquareLinearEquiv (genGabidulinCode F E b s k)
      (genGabidulinCode F E b (Module.finrank F E - s % Module.finrank F E) k) := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have : Finite F := Finite.of_fintype F
  rw [genGabidulinCode_def, genGabidulinCode_def, ← map_traceAdj_genGabidulinEndSubmodule s k]
  exact areSquareLinearEquiv_map_traceAdj b (genGabidulinEndSubmodule F E s k)

/-- Generalized Gabidulin codes with twist parameters `s` and
`Module.finrank F E - s % Module.finrank F E` have equal code tensor rank. -/
theorem codeTensorRank_genGabidulinCode_sub {F : Type*} [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (s k : ℕ) :
    codeTensorRank (genGabidulinCode F E b s k) =
      codeTensorRank (genGabidulinCode F E b (Module.finrank F E - s % Module.finrank F E) k) :=
  codeTensorRank_eq_of_areSquareLinearEquiv (areSquareLinearEquiv_genGabidulinCode_sub b s k)

end Equivalences

/-! ### 4. Concrete Non-Vacuity Witness on `GaloisField 2 4` over `ZMod 2` -/

section ConcreteWitness

/-- Concrete witness over `ZMod 2` and `GaloisField 2 4` ($n = 4$, $k = 2$, $s = 1$ vs $s = 3$):
dimension `8`, minimum rank distance `3`, `IsMRD`, `IsSetMRD`, `10 ≤ codeTensorRank`,
distinctness `C₁ ≠ C₃`, and square linear equivalence `AreSquareLinearEquiv C₁ C₃`. -/
theorem genGabidulinCode_galoisField_two_four_witness :
    let F := ZMod 2
    let E := GaloisField 2 4
    let b := Module.finBasis F E
    let C₁ := genGabidulinCode F E b 1 2
    let C₃ := genGabidulinCode F E b 3 2
    Module.finrank F C₁ = 8 ∧
      minRankDist (C₁ : Set (Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F)) =
        3 ∧
      IsMRD C₁ ∧
      IsSetMRD (C₁ : Set (Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F)) ∧
      10 ≤ codeTensorRank C₁ ∧
      C₁ ≠ C₃ ∧
      AreSquareLinearEquiv C₁ C₃ := by
  let F := ZMod 2; let E := GaloisField 2 4; let b := Module.finBasis F E
  let C₁ : Submodule F (Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F) :=
    genGabidulinCode F E b 1 2
  let C₃ : Submodule F (Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F) :=
    genGabidulinCode F E b 3 2
  have hdim : Module.finrank F E = 4 := GaloisField.finrank 2 (by norm_num)
  have hk1 : 1 ≤ 2 := by norm_num
  have hk2 : 2 ≤ Module.finrank F E := by rw [hdim]; norm_num
  have hs1 : Nat.Coprime 1 (Module.finrank F E) := Nat.coprime_one_left _
  have hfin : Module.finrank F C₁ = 8 := by rw [finrank_genGabidulinCode hk2 hs1, hdim]
  have hd : minRankDist (C₁ : Set (Matrix (Fin (Module.finrank F E))
      (Fin (Module.finrank F E)) F)) = 3 := by
    rw [minRankDist_genGabidulinCode b hk1 hk2 hs1, hdim]
  have hmrd : IsMRD C₁ := isMRD_genGabidulinCode b hk1 hk2 hs1
  have hmrdSet : IsSetMRD (C₁ : Set (Matrix (Fin (Module.finrank F E))
      (Fin (Module.finrank F E)) F)) := isSetMRD_genGabidulinCode b hk1 hk2 hs1
  have htrk : 10 ≤ codeTensorRank C₁ := by
    have h := kruskal_codeTensorRank_genGabidulinCode b hk1 hk2 hs1
    rwa [show 2 * Module.finrank F E + (Module.finrank F E - 2) = 10 by rw [hdim]] at h
  have hsq : AreSquareLinearEquiv C₁ C₃ := by
    have heq_sub : Module.finrank F E - 1 % Module.finrank F E = 3 := by rw [hdim]
    simpa only [C₁, C₃, heq_sub] using areSquareLinearEquiv_genGabidulinCode_sub b 1 2
  have hne : C₁ ≠ C₃ := by
    intro hC
    let i1 : Fin (Module.finrank F E) := ⟨1, by omega⟩
    let c : Fin (Module.finrank F E) → E := fun i ↦ if i = i1 then 1 else 0
    let f : E →ₗ[F] E := frobCoeffEval F E c
    have hf1 : f ∈ genGabidulinEndSubmodule F E 1 2 := by
      rw [mem_genGabidulinEndSubmodule_iff_frobCoeff hk2 hs1]
      intro i hi; dsimp only [f]; rw [← frobCoeffEquiv_apply, LinearEquiv.symm_apply_apply]
      have hi1 : i ≠ i1 := fun heq ↦ hi ⟨1, by omega⟩ (by rw [heq]; simp [i1, hdim])
      simp [c, hi1]
    have hAf1 : LinearMap.toMatrix b b f ∈ C₁ := mem_genGabidulinCode_iff.mpr ⟨f, hf1, rfl⟩
    rw [hC, mem_genGabidulinCode_iff] at hAf1
    obtain ⟨g, hg, hmat⟩ := hAf1
    have hfg : f = g := (LinearMap.toMatrix b b).injective hmat.symm; subst hfg
    have hs3 : Nat.Coprime 3 (Module.finrank F E) := by rw [hdim]; decide
    rw [mem_genGabidulinEndSubmodule_iff_frobCoeff hk2 hs3] at hg
    have hc1 : (frobCoeffEquiv F E).symm f i1 = 0 :=
      hg i1 fun j ↦ by fin_cases j <;> simp [i1, hdim]
    have hc1' : (frobCoeffEquiv F E).symm f i1 = 1 := by
      dsimp only [f]; rw [← frobCoeffEquiv_apply, LinearEquiv.symm_apply_apply]; simp [c]
    exact one_ne_zero (hc1'.symm.trans hc1)
  exact ⟨hfin, hd, hmrd, hmrdSet, htrk, hne, hsq⟩

end ConcreteWitness

end RankMetric
