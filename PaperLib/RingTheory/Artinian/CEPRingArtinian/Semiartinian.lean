module

public import PaperLib.RingTheory.Artinian.CEPRing
public import PaperLib.RingTheory.Artinian.Semiartinian.Basic

import PaperLib.RingTheory.SimpleModule.Socle
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Left Semiartinianity and Finiteness of Simple Classes for Left CEP Rings

Finite-subset left annihilators, radical-socle duality, finiteness of simple left module classes,
and left semiartinianity for left CEP rings.

## References

* Nasief Khlaif, Mohammad Saleh, *Further Notes on Tightness*, arXiv:2411.12410 (2025) (source
  licensed under CC BY 4.0).
-/

public section

universe u

namespace Ring

/-- Every left ideal of a left CEP ring is the left annihilator of a finite subset of the ring. -/
theorem exists_finset_leftAnnihilator_of_isLeftCEPRing {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) (I : Ideal R) :
    ∃ F : Finset R, ∀ x : R, x ∈ I ↔ ∀ y ∈ F, x * y = 0 := by
  classical
  obtain ⟨P, _, _, hP, f, hf, hess⟩ := (isLeftCEPRing_iff R).mp hCEP I
  have hcyc : ∃ c : R ⧸ I, Submodule.span R ({c} : Set (R ⧸ I)) = ⊤ := by
    refine ⟨Submodule.Quotient.mk 1, eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
    exact Submodule.mem_span_singleton.mpr
      ⟨r, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩
  obtain ⟨m, g, hg⟩ := exists_injective_fin_pi_of_isEssential_projective hcyc f hf hess
  let v : Fin m → R := g (f (Submodule.Quotient.mk 1))
  refine ⟨Finset.univ.image v, fun x ↦ ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero I, ← (hg.comp hf).eq_iff]
  simp only [Function.comp_apply, map_zero, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  have hx : g (f (Submodule.Quotient.mk x)) = x • v := by
    have hmk : (Submodule.Quotient.mk x : R ⧸ I) = x • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hmk, f.map_smul, g.map_smul]
  rw [hx, funext_iff]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Right multiplication preserves the left socle `TauCeti.socle R R` of any ring `R`. -/
theorem socle_mul_right_mem {R : Type u} [Ring R] {s : R}
    (hs : s ∈ TauCeti.socle R R) (y : R) : s * y ∈ TauCeti.socle R R :=
  TauCeti.map_socle_le (LinearMap.mulRight R y) ⟨s, hs, rfl⟩

private theorem exists_socle_annihilator_of_isMaximal {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) (M : Ideal R) [hM : M.IsMaximal] :
    ∃ s ∈ TauCeti.socle R R, s ≠ 0 ∧ (∀ m ∈ M, m * s = 0) ∧
      IsSimpleModule R (Ideal.span ({s} : Set R)) := by
  obtain ⟨F, hF⟩ := exists_finset_leftAnnihilator_of_isLeftCEPRing hCEP M
  have h1 : ¬ (∀ y ∈ F, (1 : R) * y = 0) :=
    fun hall ↦ hM.ne_top (Ideal.eq_top_of_isUnit_mem M ((hF 1).mpr hall) isUnit_one)
  push Not at h1
  obtain ⟨s, hsF, hs1⟩ := h1
  rw [one_mul] at hs1
  have hMs : ∀ m ∈ M, m * s = 0 := fun m hm ↦ (hF m).mp hm s hsF
  let φ : (R ⧸ M) →ₗ[R] R :=
    Submodule.liftQ M (LinearMap.mulRight R s) fun m hm ↦ LinearMap.mem_ker.mpr (hMs m hm)
  have hSimpleQ : IsSimpleModule R (R ⧸ M) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨M, hM, ⟨Submodule.quotEquivOfEq M M rfl⟩⟩
  have hφ_ne : φ ≠ 0 := fun h0 ↦
    hs1 (by simpa [φ] using LinearMap.congr_fun h0 (Submodule.Quotient.mk 1))
  have hφ_inj : Function.Injective φ :=
    LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right fun htop ↦
      hφ_ne (LinearMap.ext fun q ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
  have hrange : LinearMap.range φ = Ideal.span ({s} : Set R) := by
    ext x
    simp only [LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective M q
      exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨Submodule.Quotient.mk r, rfl⟩
  let eqv : (R ⧸ M) ≃ₗ[R] Ideal.span ({s} : Set R) :=
    (LinearEquiv.ofInjective φ hφ_inj).trans (LinearEquiv.ofEq _ _ hrange)
  have hSimpleS : IsSimpleModule R (Ideal.span ({s} : Set R)) :=
    IsSimpleModule.congr eqv.symm
  have hsSoc : s ∈ TauCeti.socle R R :=
    TauCeti.le_socle hSimpleS (Ideal.mem_span_singleton_self s)
  exact ⟨s, hsSoc, hs1, hMs, hSimpleS⟩

/-- In a left CEP ring, `Ring.jacobson R` equals the left annihilator of `TauCeti.socle R R`. -/
theorem mem_jacobson_iff_mul_socle_eq_zero {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) (x : R) :
    x ∈ Ring.jacobson R ↔ ∀ s ∈ TauCeti.socle R R, x * s = 0 := by
  constructor
  · intro hx s hs
    have : IsSemisimpleModule R (TauCeti.socle R R) := TauCeti.isSemisimpleModule_socle
    have hann := IsSemisimpleModule.jacobson_le_annihilator R (TauCeti.socle R R) hx
    exact congrArg Subtype.val (Module.mem_annihilator.mp hann ⟨s, hs⟩)
  · intro hxs
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    by_contra hno
    have hne_top : Ideal.span ({1 + y * x} : Set R) ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : R) ∈ Ideal.span ({1 + y * x} : Set R) := htop ▸ Submodule.mem_top
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h1
      refine hno ⟨z, ?_⟩
      rw [Ideal.mem_bot]
      have hexp : z * y * x + z - 1 = z * (1 + y * x) - 1 := by
        rw [mul_add, mul_one, mul_assoc, add_comm (z * (y * x)) z]
      rw [hexp, hz, sub_self]
    obtain ⟨M, hMmax, hleM⟩ := Ideal.exists_le_maximal _ hne_top
    obtain ⟨s, hsSoc, hs0, hMs, _⟩ := exists_socle_annihilator_of_isMaximal hCEP M
    have hmemM : 1 + y * x ∈ M := hleM (Ideal.mem_span_singleton_self _)
    have hmul := hMs (1 + y * x) hmemM
    rw [add_mul, one_mul, mul_assoc, hxs s hsSoc, mul_zero, add_zero] at hmul
    exact hs0 hmul

private theorem eq_zero_of_sum_mul_mem_jacobson {R : Type u} [Ring R] :
    ∀ {n : ℕ} (c : Fin n → R) (U : Fin n → Fin n → R),
      (∀ i j, U i j ∈ Ring.jacobson R) →
      (∀ k, c k = ∑ i : Fin n, c i * U i k) →
      c = 0
  | 0, c, _, _, _ => funext fun i ↦ Fin.elim0 i
  | n + 1, c, U, hU, hsum => by
    have hunit : IsUnit (1 - U (Fin.last n) (Fin.last n)) := by
      have hmem : U (Fin.last n) (Fin.last n) ∈ Ring.jacobson R := hU _ _
      simpa [sub_eq_add_neg] using
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem (-1))
    obtain ⟨v, hv⟩ := hunit
    have hlast : c (Fin.last n) * (1 - U (Fin.last n) (Fin.last n)) =
        ∑ i : Fin n, c i.castSucc * U i.castSucc (Fin.last n) := by
      have hk := hsum (Fin.last n)
      rw [Fin.sum_univ_castSucc] at hk
      rw [mul_sub, mul_one]
      exact sub_eq_of_eq_add' (hk.trans (add_comm _ _))
    have hclast : c (Fin.last n) =
        ∑ i : Fin n, c i.castSucc * (U i.castSucc (Fin.last n) * ↑v⁻¹) := by
      calc c (Fin.last n)
          = c (Fin.last n) * (1 - U (Fin.last n) (Fin.last n)) * ↑v⁻¹ := by
            rw [mul_assoc, ← hv, Units.mul_inv, mul_one]
        _ = (∑ i : Fin n, c i.castSucc * U i.castSucc (Fin.last n)) * ↑v⁻¹ := by rw [hlast]
        _ = ∑ i : Fin n, c i.castSucc * (U i.castSucc (Fin.last n) * ↑v⁻¹) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    let c' : Fin n → R := fun i ↦ c i.castSucc
    let U' : Fin n → Fin n → R := fun i j ↦
      U i.castSucc j.castSucc +
        U i.castSucc (Fin.last n) * ↑v⁻¹ * U (Fin.last n) j.castSucc
    have hU' : ∀ i j, U' i j ∈ Ring.jacobson R := fun i j ↦ by
      refine (Ring.jacobson R).add_mem (hU _ _) ?_
      exact (Ring.jacobson R).mul_mem_left _ (hU _ _)
    have hsum' : ∀ k : Fin n, c' k = ∑ i : Fin n, c' i * U' i k := fun k ↦ by
      have hk := hsum k.castSucc
      rw [Fin.sum_univ_castSucc, hclast, Finset.sum_mul] at hk
      calc c' k
          = (∑ i : Fin n, c' i * U i.castSucc k.castSucc) +
              ∑ i : Fin n, c' i * (U i.castSucc (Fin.last n) * ↑v⁻¹) *
                U (Fin.last n) k.castSucc := hk
        _ = ∑ i : Fin n, c' i * U' i k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [U', mul_add, mul_assoc]
    have hc'0 : c' = 0 := eq_zero_of_sum_mul_mem_jacobson c' U' hU' hsum'
    have hc_cast : ∀ i : Fin n, c i.castSucc = 0 := fun i ↦ congrFun hc'0 i
    ext k
    refine Fin.lastCases ?_ hc_cast k
    rw [hclast]
    simp [hc_cast]

private theorem exists_entry_notMem_jacobson_of_mul_eq_self {A : Type u} [Ring A] {n : ℕ}
    (E : Matrix (Fin n) (Fin n) A) (hidem : E * E = E) (hne : E ≠ 0) :
    ∃ i j : Fin n, E i j ∉ Ring.jacobson A := by
  by_contra hall
  push Not at hall
  apply hne
  ext i k
  have hrow : ∀ m : Fin n, E i m = ∑ j : Fin n, E i j * E j m := fun m ↦ by
    simpa [Matrix.mul_apply] using (congrFun (congrFun hidem i) m).symm
  exact congrFun (eq_zero_of_sum_mul_mem_jacobson (E i) E hall hrow) k

private theorem socle_mul_eq_zero_of_ker_isEssential {R : Type u} [Ring R]
    {P : Type u} [AddCommGroup P] [Module R P] (Φ : P →ₗ[R] R)
    (hess : TauCeti.IsEssential (LinearMap.ker Φ)) (y : P) :
    ∀ s ∈ TauCeti.socle R R, s * Φ y = 0 := by
  let K : Ideal R :=
    { carrier := {a : R | a * Φ y = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) * Φ y = 0
        rw [add_mul, ha, hb, add_zero]
      zero_mem' := zero_mul (Φ y)
      smul_mem' := fun r {a} ha ↦ by
        change (r * a) * Φ y = 0
        rw [mul_assoc, ha, mul_zero] }
  suffices hle : TauCeti.socle R R ≤ K from fun s hs ↦ hle hs
  rw [TauCeti.socle_le_iff]
  intro T hT
  by_contra hnotle
  have hdisj : T ⊓ K = ⊥ :=
    (eq_bot_or_eq_top (Submodule.comap T.subtype K)).elim
      (fun h ↦ le_bot_iff.mp fun x ⟨hxT, hxK⟩ ↦ by
        have hx0 : (⟨x, hxT⟩ : T) ∈ Submodule.comap T.subtype K := hxK
        rw [h] at hx0
        exact (Submodule.mem_bot R).mpr (congrArg Subtype.val ((Submodule.mem_bot R).mp hx0)))
      (fun h ↦ absurd (fun x hxT ↦ by
        have hmem : (⟨x, hxT⟩ : T) ∈ Submodule.comap T.subtype K := h ▸ Submodule.mem_top
        exact hmem) hnotle)
  let ψ : R →ₗ[R] P := LinearMap.toSpanSingleton R P y
  by_cases hTy : T.map ψ = ⊥
  · refine hnotle fun t ht ↦ ?_
    have ht0 : t • y = 0 :=
      (Submodule.mem_bot R).mp (hTy ▸ Submodule.mem_map_of_mem ht)
    change t * Φ y = 0
    rw [← smul_eq_mul, ← Φ.map_smul, ht0, map_zero]
  · have hmeet : LinearMap.ker Φ ⊓ T.map ψ ≠ ⊥ := fun h0 ↦
      hTy ((TauCeti.isEssential_iff.mp hess) (T.map ψ) h0)
    obtain ⟨z, ⟨hzKer, ⟨t, htT, rfl⟩⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp hmeet
    have htK : t ∈ K := by
      change t * Φ y = 0
      rw [← smul_eq_mul, ← Φ.map_smul]
      exact hzKer
    have ht0 : t = 0 := (Submodule.mem_bot R).mp (hdisj ▸ ⟨htT, htK⟩)
    exact hz0 (by simp [ψ, ht0])

private theorem exists_cep_matrix {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) (I : Ideal R) :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P)
      (f : (R ⧸ I) →ₗ[R] P) (s : P →ₗ[R] (P →₀ R))
      (n : ℕ) (p : Fin n → P),
      Function.Injective f ∧
      TauCeti.IsEssential (LinearMap.range f) ∧
      (∀ y : P, (Finsupp.linearCombination R id) (s y) = y) ∧
      (f (Submodule.Quotient.mk 1) =
        ∑ i : Fin n, (s (f (Submodule.Quotient.mk 1)) (p i)) • p i) ∧
      (∀ i : Fin n, s (f (Submodule.Quotient.mk 1)) (p i) ≠ 0) ∧
      (∀ i j : Fin n, ∀ t ∈ TauCeti.socle R R,
        t * (s (p i) (p j) - ∑ k : Fin n, s (p i) (p k) * s (p k) (p j)) = 0) := by
  classical
  obtain ⟨P, hAG, hMod, hP, f, hf, hess⟩ := (isLeftCEPRing_iff R).mp hCEP I
  obtain ⟨s, hs⟩ := Module.projective_def.mp hP
  let x0 : P := f (Submodule.Quotient.mk 1)
  let S0 : Finset P := (s x0).support
  let eS : S0 ≃ Fin S0.card := S0.equivFin
  let p : Fin S0.card → P := fun i ↦ (eS.symm i).val
  have hlin : ∀ y : P, (Finsupp.linearCombination R id) (s y) = y := hs
  have hcsum : ∀ y : P, (∀ q ∉ S0, s y q = 0) →
      y = ∑ i : Fin S0.card, (s y (p i)) • p i := fun y hy ↦ by
    have hsub : (s y).support ⊆ S0 := fun q hq ↦
      by_contra fun hnq ↦ Finsupp.mem_support_iff.mp hq (hy q hnq)
    calc y = ∑ q ∈ (s y).support, s y q • q := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (hlin y).symm
      _ = ∑ q ∈ S0, s y q • q := Finset.sum_subset hsub (fun q _ hq ↦ by
          rw [Finsupp.notMem_support_iff.mp hq, zero_smul])
      _ = ∑ q ∈ S0.attach, s y q.val • q.val := (S0.sum_attach fun q ↦ s y q • q).symm
      _ = ∑ i : Fin S0.card, s y (p i) • p i :=
          (Equiv.sum_comp eS.symm fun q : S0 ↦ (s y q.val) • q.val).symm
  have hx0_sum : x0 = ∑ i : Fin S0.card, (s x0 (p i)) • p i :=
    hcsum x0 (fun q hq ↦ Finsupp.notMem_support_iff.mp hq)
  refine ⟨P, hAG, hMod, f, s, S0.card, p, hf, hess, hlin, hx0_sum,
    fun i ↦ Finsupp.mem_support_iff.mp (eS.symm i).property,
    fun i j ↦ ?_⟩
  let δ : P →ₗ[R] R :=
    (FunLike.evalLinearMap R (P →₀ R) (p j)).comp s -
      ∑ k : Fin S0.card, (LinearMap.mulRight R (s (p k) (p j))).comp
        ((FunLike.evalLinearMap R (P →₀ R) (p k)).comp s)
  have hδ_x0 : δ x0 = 0 := by
    have hsum_x0 := congrArg ((FunLike.evalLinearMap R (P →₀ R) (p j)).comp s) hx0_sum
    simp only [LinearMap.comp_apply, FunLike.evalLinearMap_apply, map_sum, map_smul,
      smul_eq_mul] at hsum_x0
    simpa [δ, sub_eq_zero] using hsum_x0
  have hker_le : LinearMap.range f ≤ LinearMap.ker δ := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
    have hrx : f (Submodule.Quotient.mk r) = r • x0 := by
      have hmk : (Submodule.Quotient.mk r : R ⧸ I) = r • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hmk, f.map_smul]
    rw [LinearMap.mem_ker, hrx, δ.map_smul, hδ_x0, smul_zero]
  have hess_ker : TauCeti.IsEssential (LinearMap.ker δ) := by
    rw [TauCeti.isEssential_iff]
    intro K hK
    exact (TauCeti.isEssential_iff.mp hess) K
      (le_bot_iff.mp (hK ▸ inf_le_inf_right K hker_le))
  simpa [δ] using socle_mul_eq_zero_of_ker_isEssential δ hess_ker (p i)

/-- For every maximal left ideal `M` of a left CEP ring `R`, the simple module `R ⧸ M` embeds as
an essential simple socle into a left ideal `L` of `R` not contained in `Ring.jacobson R`. -/
theorem exists_ideal_not_le_jacobson_and_socle_equiv_of_isMaximal {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) (M : Ideal R) [hM : M.IsMaximal] :
    ∃ (L : Ideal R) (u : R),
      u ∈ L ∧ u ∉ Ring.jacobson R ∧
      TauCeti.IsEssential (TauCeti.socle R L) ∧
      Nonempty ((R ⧸ M) ≃ₗ[R] TauCeti.socle R L) := by
  classical
  have : IsSimpleModule R (R ⧸ M) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨M, hM, ⟨Submodule.quotEquivOfEq _ _ rfl⟩⟩
  obtain ⟨P, hAG, hMod, f, s, n, p, hf, hess, _, hx0_eq, hp_ne, _⟩ := exists_cep_matrix hCEP M
  let _ := hAG
  let _ := hMod
  let x0 : P := f (Submodule.Quotient.mk 1)
  have hx0_ne : x0 ≠ 0 := fun h0 ↦
    hM.ne_top (Ideal.eq_top_of_isUnit_mem M
      ((Submodule.Quotient.mk_eq_zero M).mp (hf (by simpa [x0] using h0))) isUnit_one)
  let c : Fin n → R := fun a ↦ s x0 (p a)
  let U : Fin n → Fin n → R := fun a b ↦ s (p a) (p b)
  have hc_rel : ∀ b : Fin n, c b = ∑ a : Fin n, c a * U a b := fun b ↦ by
    have h1 := congrArg ((FunLike.evalLinearMap R (P →₀ R) (p b)).comp s) hx0_eq
    simp only [LinearMap.comp_apply, FunLike.evalLinearMap_apply, map_sum, map_smul,
      smul_eq_mul] at h1
    exact h1
  have hc_ne : c ≠ 0 := fun hc0 ↦ hx0_ne <| by
    change f (Submodule.Quotient.mk 1) = 0
    rw [hx0_eq]
    exact Finset.sum_eq_zero fun a _ ↦ by
      change c a • p a = 0
      rw [congrFun hc0 a, Pi.zero_apply, zero_smul]
  have hnotJ : ¬ ∀ a b : Fin n, U a b ∈ Ring.jacobson R :=
    fun hall ↦ hc_ne (eq_zero_of_sum_mul_mem_jacobson c U hall hc_rel)
  push Not at hnotJ
  obtain ⟨a0, b0, hu_notJ⟩ := hnotJ
  let lam : P →ₗ[R] R := (FunLike.evalLinearMap R (P →₀ R) (p b0)).comp s
  have : IsSimpleModule R (LinearMap.range f) :=
    IsSimpleModule.congr (LinearEquiv.ofInjective f hf).symm
  have hlam_inj : Function.Injective lam := by
    rw [← LinearMap.ker_eq_bot]
    refine (TauCeti.isEssential_iff.mp hess) _ ?_
    let sub : Submodule R (LinearMap.range f) :=
      Submodule.comap (LinearMap.range f).subtype (LinearMap.ker lam)
    rcases eq_bot_or_eq_top sub with hbot | htop
    · refine le_bot_iff.mp fun y ⟨hyf, hyk⟩ ↦ ?_
      have hm : (⟨y, hyf⟩ : LinearMap.range f) ∈ sub := hyk
      rw [hbot] at hm
      exact (Submodule.mem_bot R).mpr (congrArg Subtype.val ((Submodule.mem_bot R).mp hm))
    · exfalso
      have hm : (⟨x0, ⟨Submodule.Quotient.mk 1, rfl⟩⟩ : LinearMap.range f) ∈ sub :=
        htop ▸ Submodule.mem_top
      exact hp_ne b0 hm
  let L : Ideal R := LinearMap.range lam
  let eqvPL : P ≃ₗ[R] L := LinearEquiv.ofInjective lam hlam_inj
  let K : Submodule R L := (LinearMap.range f).map eqvPL.toLinearMap
  have hK_ess : TauCeti.IsEssential K := (TauCeti.isEssential_map_equiv_iff eqvPL).mpr hess
  have hK_simple : IsSimpleModule R K :=
    IsSimpleModule.congr
      ((LinearEquiv.ofInjective f hf).trans
        ((LinearMap.range f).equivMapOfInjective eqvPL.toLinearMap eqvPL.injective)).symm
  have hsocL_eq : TauCeti.socle R L = K :=
    le_antisymm (TauCeti.IsEssential.socle_le hK_ess) (TauCeti.le_socle hK_simple)
  refine ⟨L, U a0 b0, ⟨p a0, rfl⟩, hu_notJ, hsocL_eq ▸ hK_ess,
    ⟨((LinearEquiv.ofInjective f hf).trans
      ((LinearMap.range f).equivMapOfInjective eqvPL.toLinearMap eqvPL.injective)).trans
        (LinearEquiv.ofEq K (TauCeti.socle R L) hsocL_eq.symm)⟩⟩

private theorem exists_cantor_branches {Ω : Type u} [Infinite Ω] :
    ∃ (κ : Cardinal.{u}) (B : Type u) (A : B → Set Ω),
      Cardinal.aleph0 ≤ κ ∧
      Cardinal.mk Ω < Cardinal.mk B ∧
      (∀ b : B, Cardinal.mk (A b) = κ) ∧
      (∀ b₁ b₂ : B, b₁ ≠ b₂ → Cardinal.mk ↥(A b₁ ∩ A b₂) < κ) := by
  classical
  let μ : Cardinal.{u} := Cardinal.mk Ω
  have hμ_inf : Cardinal.aleph0 ≤ μ := Cardinal.aleph0_le_mk Ω
  let Sc : Set Cardinal.{u} := {ν : Cardinal.{u} | μ < (2 : Cardinal.{u}) ^ ν}
  have hSc_ne : Sc.Nonempty := ⟨μ, Cardinal.cantor μ⟩
  let κ : Cardinal.{u} := sInf Sc
  have hκ_mem : κ ∈ Sc := csInf_mem hSc_ne
  have hκ_min : ∀ ν < κ, (2 : Cardinal.{u}) ^ ν ≤ μ := fun ν hν ↦
    not_lt.mp fun hlt ↦ not_lt_of_ge (csInf_le' hlt) hν
  have hκ_inf : Cardinal.aleph0 ≤ κ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
    have h2pow : ∀ k : ℕ, (2 : Cardinal.{u}) ^ (k : Cardinal.{u}) = ((2 ^ k : ℕ) : Cardinal.{u}) :=
      fun k ↦ Nat.rec (by simp) (fun m ih ↦ by
        rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Cardinal.power_add,
          Cardinal.power_one, ih, pow_succ]
        norm_cast) k
    have hpow_lt : (2 : Cardinal.{u}) ^ κ < Cardinal.aleph0 := by
      rw [hn, h2pow n]
      exact Cardinal.natCast_lt_aleph0
    exact not_lt_of_ge (hμ_inf.trans hκ_mem.le) hpow_lt
  have hκ_le_μ : κ ≤ μ := not_lt.mp fun hμ_lt ↦
    not_lt_of_ge (csInf_le' (Cardinal.cantor μ)) hμ_lt
  let X : Type u := κ.out
  have hX_mk : Cardinal.mk X = κ := Cardinal.mk_out κ
  obtain ⟨hLO, hWF, hord⟩ := Cardinal.exists_ord_eq_type_lt X
  let _ : LinearOrder X := hLO
  let T : Type u := Σ x : X, (Set.Iic x → ULift.{u} Bool)
  have hIic_lt : ∀ x : X, Cardinal.mk (Set.Iic x) < κ := fun x ↦ by
    have hlt : Cardinal.mk (Set.Iio x) < κ := by
      simpa [hX_mk] using Cardinal.mk_Iio_lt x hord
    have hle : Cardinal.mk (Set.Iic x) ≤ Cardinal.mk (Set.Iio x) + 1 := by
      have heq : (Set.Iic x : Set X) = insert x (Set.Iio x) := by
        ext y
        simp [le_iff_eq_or_lt, eq_comm]
      rw [heq]
      exact Cardinal.mk_insert_le
    refine hle.trans_lt ?_
    by_cases hfin : Cardinal.mk (Set.Iio x) < Cardinal.aleph0
    · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
      rw [hn, ← Nat.cast_one, ← Nat.cast_add]
      exact Cardinal.natCast_lt_aleph0.trans_le hκ_inf
    · rw [Cardinal.add_one_eq (not_lt.mp hfin)]
      exact hlt
  have hT_le : Cardinal.mk T ≤ μ := by
    rw [Cardinal.mk_sigma]
    have hterm : ∀ x : X, Cardinal.mk (Set.Iic x → ULift.{u} Bool) ≤ μ := fun x ↦ by
      calc Cardinal.mk (Set.Iic x → ULift.{u} Bool)
          = (2 : Cardinal.{u}) ^ Cardinal.mk (Set.Iic x) := by
            simp [Cardinal.mk_pi]
        _ ≤ μ := hκ_min _ (hIic_lt x)
    calc Cardinal.sum (fun x : X ↦ Cardinal.mk (Set.Iic x → ULift.{u} Bool))
        ≤ Cardinal.sum (fun _ : X ↦ μ) := Cardinal.sum_le_sum _ _ hterm
      _ = Cardinal.mk X * μ := Cardinal.sum_const' X μ
      _ = κ * μ := by rw [hX_mk]
      _ = max κ μ := Cardinal.mul_eq_max hκ_inf hμ_inf
      _ = μ := max_eq_right hκ_le_μ
  obtain ⟨ι⟩ := (Cardinal.le_def T Ω).mp hT_le
  let B : Type u := X → ULift.{u} Bool
  have hB_mk : Cardinal.mk B = (2 : Cardinal.{u}) ^ κ := by
    rw [← hX_mk]
    simp [B, Cardinal.mk_pi]
  let g : B → X → Ω := fun b x ↦ ι ⟨x, fun y ↦ b y.val⟩
  have hg_inj : ∀ b : B, Function.Injective (g b) := fun b x₁ x₂ h ↦
    congrArg Sigma.fst (ι.injective h)
  refine ⟨κ, B, fun b ↦ Set.range (g b), hκ_inf, hB_mk ▸ hκ_mem, fun b ↦ ?_,
    fun b₁ b₂ hne ↦ ?_⟩
  · dsimp only
    have h := Cardinal.mk_range_eq_of_injective (hg_inj b)
    simpa [hX_mk] using h
  · have hdiff_ne : {x : X | b₁ x ≠ b₂ x}.Nonempty := by
      by_contra hempty
      exact hne (funext fun x ↦ by_contra fun hx ↦ hempty ⟨x, hx⟩)
    let x0 : X := @WellFounded.min X (· < ·) hWF {x : X | b₁ x ≠ b₂ x} hdiff_ne
    have hx0_ne : b₁ x0 ≠ b₂ x0 :=
      @WellFounded.min_mem X (· < ·) hWF {x : X | b₁ x ≠ b₂ x} hdiff_ne
    have hsub : Set.range (g b₁) ∩ Set.range (g b₂) ⊆ (g b₁) '' Set.Iio x0 := by
      rintro ω ⟨⟨x₁, rfl⟩, ⟨x₂, hx₂⟩⟩
      have hsig := ι.injective hx₂.symm
      have hxeq : x₁ = x₂ := congrArg Sigma.fst hsig
      subst hxeq
      have hfun : (fun y : Set.Iic x₁ ↦ b₁ y.val) = (fun y : Set.Iic x₁ ↦ b₂ y.val) :=
        eq_of_heq (Sigma.ext_iff.mp hsig).2
      have hlt : x₁ < x0 := lt_of_not_ge fun hge ↦
        hx0_ne (congrFun hfun ⟨x0, hge⟩)
      exact ⟨x₁, hlt, rfl⟩
    calc Cardinal.mk ↥(Set.range (g b₁) ∩ Set.range (g b₂))
        ≤ Cardinal.mk ↥((g b₁) '' Set.Iio x0) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ Cardinal.mk (Set.Iio x0) := Cardinal.mk_image_le
      _ < κ := by simpa [hX_mk] using Cardinal.mk_Iio_lt x0 hord

private theorem hom_eq_zero_of_range_le_sSup_simple {R : Type u} [Ring R]
    {W : Type u} [AddCommGroup W] [Module R W] [IsSimpleModule R W]
    (S : Set (Ideal R))
    (hS : ∀ T ∈ S, IsSimpleModule R T ∧ ∀ ψ : W →ₗ[R] T, ψ = 0)
    (φ : W →ₗ[R] R) (hrange : LinearMap.range φ ≤ sSup S) : φ = 0 := by
  classical
  have hfin : ∀ F : Finset (Ideal R), (↑F : Set (Ideal R)) ⊆ S →
      ∀ ξ : W →ₗ[R] R, LinearMap.range ξ ≤ F.sup id → ξ = 0 := by
    intro F
    refine Finset.induction_on F (fun _ ξ hξ ↦ ?_) (fun T G _ ih hsub ξ hξ ↦ ?_)
    · ext x
      have hx : ξ x ∈ (⊥ : Ideal R) := by
        simpa using hξ ⟨x, rfl⟩
      exact (Submodule.mem_bot R).mp hx
    · have hTS : T ∈ S := hsub (Finset.mem_insert_self T G)
      have hGS : (↑G : Set (Ideal R)) ⊆ S :=
        Set.Subset.trans (Finset.subset_insert T G) hsub
      let K : Ideal R := G.sup id
      have hsup_eq : (insert T G).sup id = T ⊔ K := Finset.sup_insert
      by_cases hξK : LinearMap.range ξ ≤ K
      · exact ih hGS ξ hξK
      · have hex : ∃ w0 : W, ξ w0 ∉ K := by
          by_contra hall
          push Not at hall
          exact hξK fun _ ⟨w, hw⟩ ↦ hw ▸ hall w
        obtain ⟨w0, hw0⟩ := hex
        let qξ : W →ₗ[R] R ⧸ K := K.mkQ.comp ξ
        have hqξ_ne : qξ ≠ 0 := fun h0 ↦ hw0 <|
          (Submodule.Quotient.mk_eq_zero K).mp (LinearMap.congr_fun h0 w0)
        have hqξ_inj : Function.Injective qξ :=
          LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker qξ)).resolve_right
            fun htop ↦ hqξ_ne (LinearMap.ext fun x ↦
              LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
        let ιT : T →ₗ[R] R ⧸ K := K.mkQ.comp T.subtype
        have : IsSimpleModule R T := (hS T hTS).1
        have hrange_le : LinearMap.range qξ ≤ LinearMap.range ιT := by
          rintro _ ⟨x, rfl⟩
          have hxTK : ξ x ∈ T ⊔ K := hsup_eq ▸ hξ ⟨x, rfl⟩
          obtain ⟨t, ht, k, hk, htk⟩ := Submodule.mem_sup.mp hxTK
          refine ⟨⟨t, ht⟩, ?_⟩
          apply (Submodule.Quotient.eq K).mpr
          change t - ξ x ∈ K
          rw [← htk]
          simpa using K.neg_mem hk
        have hιT_ne : ιT ≠ 0 := fun h0 ↦ hqξ_ne <| LinearMap.ext fun x ↦ by
          obtain ⟨t, ht⟩ := hrange_le ⟨x, rfl⟩
          rw [← ht, h0]
          rfl
        have hιT_inj : Function.Injective ιT :=
          LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker ιT)).resolve_right
            fun htop ↦ hιT_ne (LinearMap.ext fun t ↦
              LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
        let eqvT : T ≃ₗ[R] LinearMap.range ιT := LinearEquiv.ofInjective ιT hιT_inj
        let qξ' : W →ₗ[R] LinearMap.range ιT :=
          { toFun := fun x ↦ ⟨qξ x, hrange_le ⟨x, rfl⟩⟩
            map_add' := fun x y ↦ Subtype.ext (qξ.map_add x y)
            map_smul' := fun r x ↦ Subtype.ext (qξ.map_smul r x) }
        let ψ : W →ₗ[R] T := eqvT.symm.toLinearMap.comp qξ'
        have hψ0 : ψ = 0 := (hS T hTS).2 ψ
        have hqξ0 : qξ = 0 := LinearMap.ext fun x ↦ by
          have h1 : eqvT (ψ x) = 0 := by simp [hψ0]
          have h2 : eqvT (ψ x) = qξ' x := eqvT.apply_symm_apply (qξ' x)
          exact congrArg Subtype.val (h2.symm.trans h1)
        exact absurd hqξ0 hqξ_ne
  by_contra hφ_ne
  have hex : ∃ w0 : W, φ w0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ_ne (LinearMap.ext hall)
  obtain ⟨w0, hw0⟩ := hex
  have hmem : φ w0 ∈ sSup S := hrange ⟨w0, rfl⟩
  rw [sSup_eq_iSup', Submodule.mem_iSup_iff_exists_finset] at hmem
  obtain ⟨F, hF⟩ := hmem
  let G : Finset (Ideal R) := F.image Subtype.val
  have hGS : (↑G : Set (Ideal R)) ⊆ S := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨L, _, rfl⟩
    exact L.property
  have hwG : φ w0 ∈ G.sup id := by
    have hle : (⨆ i ∈ F, (i : Ideal R)) ≤ G.sup id :=
      iSup₂_le fun i hi ↦ Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hi)
    exact hle hF
  have hW_span : Submodule.span R ({w0} : Set W) = ⊤ :=
    (eq_bot_or_eq_top (Submodule.span R ({w0} : Set W))).resolve_left fun hbot ↦
      hw0 (by
        have hw0_zero : w0 = 0 :=
          (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_span_singleton_self w0)
        rw [hw0_zero, map_zero])
  have hallG : LinearMap.range φ ≤ G.sup id := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span R ({w0} : Set W) := hW_span ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [φ.map_smul]
    exact (G.sup id).smul_mem r hwG
  exact hφ_ne (hfin G hGS φ hallG)

private theorem exists_maximal_family_of_idempotent_matrices {R : Type u} [Ring R]
    (K : Ideal R) [K.IsTwoSided] {ι : Type*}
    (n : ι → ℕ) (U : ∀ b : ι, Fin (n b) → Fin (n b) → R)
    (hidem : ∀ (b : ι) (i j : Fin (n b)),
      U b i j - ∑ k : Fin (n b), U b i k * U b k j ∈ K)
    (hne : ∀ b : ι, ∃ i j : Fin (n b), U b i j ∉ K)
    (horth : ∀ {b₁ b₂ : ι}, b₁ ≠ b₂ →
      ∀ (i₁ j₁ : Fin (n b₁)) (i₂ j₂ : Fin (n b₂)) (r : R),
        U b₁ i₁ j₁ * r * U b₂ i₂ j₂ ∈ K) :
    ∃ M' : ι → Ideal R,
      (∀ b : ι, (M' b).IsMaximal ∧ K ≤ M' b) ∧
      (∀ b₁ b₂ : ι, Nonempty ((R ⧸ M' b₁) ≃ₗ[R] (R ⧸ M' b₂)) → b₁ = b₂) := by
  classical
  let π : R →+* R ⧸ K := Ideal.Quotient.mk K
  have hex : ∀ b : ι, ∃ (i j : Fin (n b)) (y : R) (M : Ideal R),
      M.IsMaximal ∧ K ≤ M ∧ 1 + y * U b i j ∈ M := fun b ↦ by
    let E : Matrix (Fin (n b)) (Fin (n b)) (R ⧸ K) := fun i j ↦ π (U b i j)
    have hEE : E * E = E := by
      ext i j
      rw [Matrix.mul_apply]
      change ∑ k : Fin (n b), π (U b i k) * π (U b k j) = π (U b i j)
      simp_rw [← map_mul, ← map_sum]
      exact sub_eq_zero.mp (by
        rw [← map_sub]
        exact neg_eq_zero.mp (by
          rw [← map_neg, neg_sub]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hidem b i j)))
    have hEne : E ≠ 0 := by
      obtain ⟨i0, j0, hij0⟩ := hne b
      intro h0
      exact hij0 ((Ideal.Quotient.eq_zero_iff_mem).mp (congrFun (congrFun h0 i0) j0))
    obtain ⟨i, j, hijJ⟩ := exists_entry_notMem_jacobson_of_mul_eq_self E hEE hEne
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hijJ
    push Not at hijJ
    obtain ⟨ybar, hybar⟩ := hijJ
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
    have hspan_ne : Ideal.span ({1 + π y * E i j} : Set (R ⧸ K)) ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : R ⧸ K) ∈ Ideal.span ({1 + π y * E i j} : Set (R ⧸ K)) :=
        htop ▸ Submodule.mem_top
      obtain ⟨zbar, hz⟩ := Ideal.mem_span_singleton'.mp h1
      refine hybar zbar (Ideal.mem_bot.mpr ?_)
      have hexp : zbar * π y * E i j + zbar - 1 = zbar * (1 + π y * E i j) - 1 := by
        rw [mul_add, mul_one, mul_assoc, add_comm (zbar * (π y * E i j)) zbar]
      rw [hexp, hz, sub_self]
    obtain ⟨Mbar, hMbar_max, hleMbar⟩ := Ideal.exists_le_maximal _ hspan_ne
    let M : Ideal R :=
      { carrier := {r : R | π r ∈ Mbar}
        add_mem' := fun {a c} ha hc ↦ by
          change π (a + c) ∈ Mbar
          rw [map_add]
          exact Mbar.add_mem ha hc
        zero_mem' := by
          change π 0 ∈ Mbar
          rw [map_zero]
          exact Mbar.zero_mem
        smul_mem' := fun a {c} hc ↦ by
          change π (a * c) ∈ Mbar
          rw [map_mul]
          exact Mbar.mul_mem_left (π a) hc }
    have hKM : K ≤ M := fun r hr ↦ by
      change π r ∈ Mbar
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hr]
      exact Mbar.zero_mem
    have hM_max : M.IsMaximal := by
      rw [Ideal.isMaximal_def]
      refine ⟨fun htop ↦ hMbar_max.ne_top (eq_top_iff.mpr fun q _ ↦ ?_), fun L hML ↦ ?_⟩
      · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hmr : r ∈ M := htop ▸ Submodule.mem_top
        exact hmr
      · obtain ⟨r, hrL, hrM⟩ := exists_mem_notMem_of_lt hML
        have hsup : Mbar ⊔ Ideal.span ({π r} : Set (R ⧸ K)) = ⊤ :=
          (Ideal.isMaximal_def.mp hMbar_max).2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ by
            have hpr : π r ∈ Mbar :=
              heq ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self (π r))
            exact hrM hpr)
        have h1 : (1 : R ⧸ K) ∈ Mbar ⊔ Ideal.span ({π r} : Set (R ⧸ K)) :=
          hsup ▸ Submodule.mem_top
        obtain ⟨mbar, hmbar, cr, hcr, hmcr⟩ := Submodule.mem_sup.mp h1
        obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective mbar
        obtain ⟨cbar, rfl⟩ := Ideal.mem_span_singleton'.mp hcr
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cbar
        have hdiff : 1 - (m + c * r) ∈ K := (Ideal.Quotient.eq_zero_iff_mem).mp <| by
          rw [map_sub, map_one, map_add, map_mul, hmcr, sub_self]
        have h1L : (1 : R) ∈ L := by
          have hmemL : (1 - (m + c * r)) + (m + c * r) ∈ L :=
            L.add_mem (hML.le (hKM hdiff))
              (L.add_mem (hML.le hmbar) (L.mul_mem_left c hrL))
          simpa using hmemL
        exact Ideal.eq_top_of_isUnit_mem L h1L isUnit_one
    have hmem1 : 1 + y * U b i j ∈ M := by
      change π (1 + y * U b i j) ∈ Mbar
      rw [map_add, map_one, map_mul]
      exact hleMbar (Ideal.mem_span_singleton_self _)
    exact ⟨i, j, y, M, hM_max, hKM, hmem1⟩
  choose idxI idxJ y M' hM'_max hKM' hmemM' using hex
  refine ⟨M', fun b ↦ ⟨hM'_max b, hKM' b⟩, fun b₁ b₂ ⟨ψ⟩ ↦ ?_⟩
  by_contra hne_b
  obtain ⟨r0, hr0⟩ := Submodule.Quotient.mk_surjective (M' b₁) (ψ.symm (Submodule.Quotient.mk 1))
  obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective (M' b₂) (ψ (Submodule.Quotient.mk 1))
  have hmk1_b1 : (Submodule.Quotient.mk 1 : R ⧸ M' b₁) =
      (-y b₁) • Submodule.Quotient.mk (U b₁ (idxI b₁) (idxJ b₁)) := by
    apply (Submodule.Quotient.eq (M' b₁)).mpr
    change 1 - (-y b₁) * U b₁ (idxI b₁) (idxJ b₁) ∈ M' b₁
    simpa [sub_eq_add_neg, mul_assoc] using hmemM' b₁
  have hq0 : (Submodule.Quotient.mk r0 : R ⧸ M' b₁) =
      (r0 * -y b₁) • Submodule.Quotient.mk (U b₁ (idxI b₁) (idxJ b₁)) := by
    calc (Submodule.Quotient.mk r0 : R ⧸ M' b₁)
        = r0 • Submodule.Quotient.mk 1 := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      _ = (r0 * -y b₁) • Submodule.Quotient.mk (U b₁ (idxI b₁) (idxJ b₁)) := by
          rw [hmk1_b1, mul_smul]
  have hψ1 : (Submodule.Quotient.mk 1 : R ⧸ M' b₂) =
      Submodule.Quotient.mk (r0 * -y b₁ * U b₁ (idxI b₁) (idxJ b₁) * d) := by
    calc (Submodule.Quotient.mk 1 : R ⧸ M' b₂)
        = ψ (Submodule.Quotient.mk r0) := by rw [hr0, ψ.apply_symm_apply]
      _ = (r0 * -y b₁) • ψ (Submodule.Quotient.mk (U b₁ (idxI b₁) (idxJ b₁))) := by
          rw [hq0, ψ.map_smul]
      _ = (r0 * -y b₁) • (U b₁ (idxI b₁) (idxJ b₁) • ψ (Submodule.Quotient.mk 1)) := by
          have h1 : (Submodule.Quotient.mk (U b₁ (idxI b₁) (idxJ b₁)) : R ⧸ M' b₁) =
              U b₁ (idxI b₁) (idxJ b₁) • Submodule.Quotient.mk 1 := by
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
          rw [h1, ψ.map_smul]
      _ = Submodule.Quotient.mk (r0 * -y b₁ * U b₁ (idxI b₁) (idxJ b₁) * d) := by
          rw [← hd, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
            smul_eq_mul, smul_eq_mul]
          simp only [mul_assoc]
  have hmk1_b2 : (Submodule.Quotient.mk 1 : R ⧸ M' b₂) =
      (-(y b₂ * U b₂ (idxI b₂) (idxJ b₂))) • Submodule.Quotient.mk 1 := by
    apply (Submodule.Quotient.eq (M' b₂)).mpr
    change 1 - (-(y b₂ * U b₂ (idxI b₂) (idxJ b₂))) * 1 ∈ M' b₂
    simpa [sub_eq_add_neg] using hmemM' b₂
  have hzero : (Submodule.Quotient.mk 1 : R ⧸ M' b₂) = 0 := by
    rw [hmk1_b2, hψ1, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    have hmemK : U b₂ (idxI b₂) (idxJ b₂) * (r0 * -y b₁) * U b₁ (idxI b₁) (idxJ b₁) ∈ K :=
      horth (Ne.symm hne_b) _ _ _ _ (r0 * -y b₁)
    have hmemK2 : -(y b₂ * U b₂ (idxI b₂) (idxJ b₂)) *
        (r0 * -y b₁ * U b₁ (idxI b₁) (idxJ b₁) * d) ∈ K := by
      have hassoc : -(y b₂ * U b₂ (idxI b₂) (idxJ b₂)) *
          (r0 * -y b₁ * U b₁ (idxI b₁) (idxJ b₁) * d) =
          (-y b₂) * ((U b₂ (idxI b₂) (idxJ b₂) * (r0 * -y b₁) * U b₁ (idxI b₁) (idxJ b₁)) * d) := by
        simp only [neg_mul, mul_assoc]
      rw [hassoc]
      exact K.mul_mem_left (-y b₂) (Ideal.mul_mem_right d K hmemK)
    exact hKM' b₂ hmemK2
  exact (hM'_max b₂).ne_top (Ideal.eq_top_of_isUnit_mem (M' b₂)
    ((Submodule.Quotient.mk_eq_zero (M' b₂)).mp hzero) isUnit_one)

/-- A left CEP ring admits only finitely many isomorphism classes of simple left modules. -/
theorem exists_finite_simple_representatives_of_isLeftCEPRing {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) :
    ∃ (m : ℕ) (M : Fin m → Ideal R),
      (∀ i : Fin m, (M i).IsMaximal) ∧
      (∀ i j : Fin m, Nonempty ((R ⧸ M i) ≃ₗ[R] (R ⧸ M j)) → i = j) ∧
      (∀ N : Ideal R, N.IsMaximal → ∃ i : Fin m, Nonempty ((R ⧸ N) ≃ₗ[R] (R ⧸ M i))) := by
  classical
  let MaxId : Type u := {N : Ideal R // N.IsMaximal}
  let s : Setoid MaxId :=
    { r := fun N₁ N₂ ↦ Nonempty ((R ⧸ N₁.val) ≃ₗ[R] (R ⧸ N₂.val))
      iseqv :=
        { refl := fun N ↦ ⟨LinearEquiv.refl R (R ⧸ N.val)⟩
          symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ } }
  let Ω : Type u := Quotient s
  suffices hFin : Finite Ω by
    let eqv : Ω ≃ Fin (Nat.card Ω) := Finite.equivFin Ω
    refine ⟨Nat.card Ω, fun i ↦ (Quotient.out (eqv.symm i)).val,
      fun i ↦ (Quotient.out (eqv.symm i)).property, fun i j hij ↦ ?_, fun N hN ↦ ?_⟩
    · apply eqv.symm.injective
      exact Quotient.out_equiv_out.mp hij
    · let ω : Ω := Quotient.mk s ⟨N, hN⟩
      refine ⟨eqv ω, ?_⟩
      exact (Quotient.mk_out (s := s) ⟨N, hN⟩).elim fun e ↦
        ⟨e.symm.trans (Submodule.quotEquivOfEq _ _
          (congrArg Subtype.val (congrArg Quotient.out (eqv.symm_apply_apply ω)).symm))⟩
  by_contra hInf
  have : Infinite Ω := not_finite_iff_infinite.mp hInf
  obtain ⟨κ, B, A, hκ_inf, hμ_lt_B, hAb_eq, hAb_inter⟩ := exists_cantor_branches (Ω := Ω)
  have h0_lt_κ : (0 : Cardinal.{u}) < κ :=
    (Nat.cast_zero (R := Cardinal.{u}) ▸ Cardinal.natCast_lt_aleph0 (n := 0)).trans_le hκ_inf
  let rep : Ω → MaxId := Quotient.out
  let W : Ω → Type u := fun α ↦ R ⧸ (rep α).val
  have hW_simple : ∀ α : Ω, IsSimpleModule R (R ⧸ (rep α).val) := fun α ↦
    isSimpleModule_iff_quot_maximal.mpr
      ⟨(rep α).val, (rep α).property, ⟨Submodule.quotEquivOfEq _ _ rfl⟩⟩
  let S_set : Ω → Set (Ideal R) := fun α ↦
    {T : Ideal R | Nonempty ((R ⧸ (rep α).val) ≃ₗ[R] T)}
  let H : Ω → Ideal R := fun α ↦ sSup (S_set α)
  have hS_simple : ∀ (α : Ω) (T : Ideal R), T ∈ S_set α → IsSimpleModule R T := by
    rintro α T ⟨e⟩
    have := hW_simple α
    exact IsSimpleModule.congr e.symm
  have hH_le_soc : ∀ α : Ω, H α ≤ TauCeti.socle R R := fun α ↦
    sSup_le fun T hT ↦ TauCeti.le_socle (hS_simple α T hT)
  have hH_ne_bot : ∀ α : Ω, H α ≠ ⊥ := fun α ↦ by
    have := (rep α).property
    obtain ⟨x, _, hx0, hMx, _⟩ := exists_socle_annihilator_of_isMaximal hCEP (rep α).val
    let φ : (R ⧸ (rep α).val) →ₗ[R] R :=
      Submodule.liftQ (rep α).val (LinearMap.mulRight R x)
        fun m hm ↦ LinearMap.mem_ker.mpr (hMx m hm)
    have := hW_simple α
    have hφ_ne : φ ≠ 0 := fun h0 ↦
      hx0 (by simpa [φ] using LinearMap.congr_fun h0 (Submodule.Quotient.mk 1))
    have hφ_inj : Function.Injective φ :=
      LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right fun htop ↦
        hφ_ne (LinearMap.ext fun q ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
    have hmem_S : LinearMap.range φ ∈ S_set α := ⟨LinearEquiv.ofInjective φ hφ_inj⟩
    intro hbot
    have hx_mem : x ∈ H α := le_sSup hmem_S ⟨Submodule.Quotient.mk 1, by simp [φ]⟩
    exact hx0 ((Submodule.mem_bot R).mp (hbot ▸ hx_mem))
  have hH_mul_right : ∀ (α : Ω) {x : R}, x ∈ H α → ∀ y : R, x * y ∈ H α := by
    intro α x hx y
    have hle : H α ≤ Submodule.comap (LinearMap.mulRight R y) (H α) := by
      refine sSup_le fun T ⟨e⟩ ↦ ?_
      intro t ht
      change t * y ∈ H α
      let ψ : (R ⧸ (rep α).val) →ₗ[R] R :=
        (LinearMap.mulRight R y).comp (T.subtype.comp e.toLinearMap)
      by_cases hψ : ψ = 0
      · have hty0 : t * y = 0 := by
          obtain ⟨q, hq⟩ := e.surjective ⟨t, ht⟩
          have hz := LinearMap.congr_fun hψ q
          simpa [ψ, hq] using hz
        rw [hty0]
        exact (H α).zero_mem
      · have := hW_simple α
        have hψ_inj : Function.Injective ψ :=
          LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker ψ)).resolve_right fun htop ↦
            hψ (LinearMap.ext fun q ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
        have hmem_S : LinearMap.range ψ ∈ S_set α := ⟨LinearEquiv.ofInjective ψ hψ_inj⟩
        obtain ⟨q, hq⟩ := e.surjective ⟨t, ht⟩
        exact le_sSup hmem_S ⟨q, by simp [ψ, hq]⟩
    exact hle hx
  have hno_hom : ∀ {α β : Ω}, α ≠ β → ∀ (T : Ideal R), T ∈ S_set α →
      ∀ φ : (R ⧸ (rep β).val) →ₗ[R] T, φ = 0 := by
    intro α β hne T ⟨e⟩ φ
    by_contra hφ
    have := hW_simple β
    have := hS_simple α T ⟨e⟩
    have hφ_inj : Function.Injective φ :=
      LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right fun htop ↦
        hφ (LinearMap.ext fun q ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
    have hφ_surj : Function.Surjective φ := fun t ↦ by
      have htop : LinearMap.range φ = ⊤ :=
        (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦ hφ <|
          LinearMap.ext fun q ↦ (Submodule.mem_bot R).mp (hbot ▸ ⟨q, rfl⟩)
      have hmem : t ∈ LinearMap.range φ := htop ▸ Submodule.mem_top
      exact hmem
    let eqv : (R ⧸ (rep β).val) ≃ₗ[R] (R ⧸ (rep α).val) :=
      (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).trans e.symm
    have heqv_s : s (rep β) (rep α) := ⟨eqv⟩
    exact hne (Quotient.out_equiv_out.mp heqv_s).symm
  let supp : R → Set Ω := fun x ↦ {α : Ω | ∃ h ∈ H α, h * x ≠ 0}
  have hsupp_zero : supp 0 = ∅ := by
    ext α
    simp [supp]
  have hsupp_add : ∀ x y : R, supp (x + y) ⊆ supp x ∪ supp y := by
    rintro x y α ⟨h, hh, hne0⟩
    by_contra hnot
    have h1 : ∀ h' ∈ H α, h' * x = 0 := fun h' hh' ↦
      by_contra fun hx ↦ hnot (Or.inl ⟨h', hh', hx⟩)
    have h2 : ∀ h' ∈ H α, h' * y = 0 := fun h' hh' ↦
      by_contra fun hy ↦ hnot (Or.inr ⟨h', hh', hy⟩)
    exact hne0 (by rw [mul_add, h1 h hh, h2 h hh, add_zero])
  have hsupp_mul_left : ∀ r x : R, supp (r * x) ⊆ supp x := by
    rintro r x α ⟨h, hh, hne0⟩
    exact ⟨h * r, hH_mul_right α hh r, by rwa [mul_assoc]⟩
  have hsupp_mul_right : ∀ x r : R, supp (x * r) ⊆ supp x := by
    rintro x r α ⟨h, hh, hne0⟩
    exact ⟨h, hh, fun h0 ↦ hne0 (by rw [← mul_assoc, h0, zero_mul])⟩
  let I0 : Ideal R :=
    { carrier := {x : R | Cardinal.mk (supp x) < κ}
      add_mem' := fun {x y} hx hy ↦ by
        refine (Cardinal.mk_le_mk_of_subset (hsupp_add x y)).trans_lt ?_
        exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ_inf hx hy)
      zero_mem' := by
        change Cardinal.mk (supp 0) < κ
        rw [hsupp_zero, Cardinal.mk_eq_zero]
        exact h0_lt_κ
      smul_mem' := fun r {x} hx ↦
        (Cardinal.mk_le_mk_of_subset (hsupp_mul_left r x)).trans_lt hx }
  have hI0_two : I0.IsTwoSided :=
    ⟨fun {x} r hx ↦ (Cardinal.mk_le_mk_of_subset (hsupp_mul_right x r)).trans_lt hx⟩
  have hbranch : ∀ b : B, ∃ (nb : ℕ) (Ub : Fin nb → Fin nb → R),
      (∀ i j : Fin nb, Ub i j - ∑ k : Fin nb, Ub i k * Ub k j ∈ I0) ∧
      (∀ β : Ω, β ∉ A b → ∀ i j : Fin nb, ∀ h ∈ H β, h * Ub i j = 0) ∧
      (∀ α ∈ A b, ∃ i j : Fin nb, ∃ h ∈ H α, h * Ub i j ≠ 0) := fun b ↦ by
    let SA : Set (Ideal R) := ⋃ α ∈ A b, S_set α
    let SAc : Set (Ideal R) := ⋃ β ∈ (A b)ᶜ, S_set β
    let NA : Ideal R := sSup SA
    let NAc : Ideal R := sSup SAc
    have hdisj_N : Disjoint NA NAc := by
      rw [Submodule.disjoint_def]
      intro x hxA hxAc
      by_contra hx0
      let Rx : Submodule R (TauCeti.socle R R) :=
        Submodule.comap (TauCeti.socle R R).subtype (Ideal.span ({x} : Set R))
      have hNA_soc : NA ≤ TauCeti.socle R R := sSup_le fun T hT ↦ by
        rcases Set.mem_iUnion₂.mp hT with ⟨α, _, hTα⟩
        exact TauCeti.le_socle (hS_simple α T hTα)
      have hxSoc : x ∈ TauCeti.socle R R := hNA_soc hxA
      have hRx_ne : Rx ≠ ⊥ := fun hbot ↦ by
        have hm : (⟨x, hxSoc⟩ : TauCeti.socle R R) ∈ Rx := Ideal.mem_span_singleton_self x
        rw [hbot] at hm
        exact hx0 (congrArg Subtype.val ((Submodule.mem_bot R).mp hm))
      have : IsSemisimpleModule R (TauCeti.socle R R) := TauCeti.isSemisimpleModule_socle
      have : IsSemisimpleModule R Rx := inferInstance
      have : Nontrivial Rx := Submodule.nontrivial_iff_ne_bot.mpr hRx_ne
      have hSocRx : TauCeti.socle R Rx ≠ ⊥ := by
        rw [TauCeti.socle_eq_top (M := Rx)]
        exact top_ne_bot
      have hhasSimple : ∃ T0 : Submodule R Rx, IsSimpleModule R T0 := by
        by_contra hnoS
        push Not at hnoS
        exact hSocRx (TauCeti.socle_eq_bot_iff.mpr hnoS)
      obtain ⟨T0, hT0⟩ := hhasSimple
      have : IsSimpleModule R T0 := hT0
      let ιRx : T0 →ₗ[R] R := (TauCeti.socle R R).subtype.comp (Rx.subtype.comp T0.subtype)
      have hιRx_inj : Function.Injective ιRx :=
        (TauCeti.socle R R).subtype_injective.comp
          (Rx.subtype_injective.comp T0.subtype_injective)
      have : IsSimpleModule R (LinearMap.range ιRx) :=
        @IsSimpleModule.congr R _ (LinearMap.range ιRx) _ _ T0 _ _
          (LinearEquiv.ofInjective ιRx hιRx_inj).symm hT0
      obtain ⟨M0, hM0_max, ⟨eqvM0⟩⟩ :=
        (isSimpleModule_iff_quot_maximal (R := R) (M := LinearMap.range ιRx)).mp
          ‹IsSimpleModule R (LinearMap.range ιRx)›
      let γ0 : Ω := Quotient.mk s ⟨M0, hM0_max⟩
      have hγ0_eqv : Nonempty ((R ⧸ (rep γ0).val) ≃ₗ[R] (R ⧸ M0)) :=
        Quotient.mk_out (s := s) ⟨M0, hM0_max⟩
      obtain ⟨eγ0⟩ := hγ0_eqv
      let φ0 : (R ⧸ (rep γ0).val) →ₗ[R] R :=
        (LinearMap.range ιRx).subtype.comp (eqvM0.symm.toLinearMap.comp eγ0.toLinearMap)
      have hφ0_ne : φ0 ≠ 0 := fun h0 ↦ by
        have : Nontrivial T0 := hT0.nontrivial
        obtain ⟨t0, ht0⟩ := exists_ne (0 : T0)
        have h2 := LinearMap.congr_fun h0 (eγ0.symm (eqvM0 ⟨ιRx t0, ⟨t0, rfl⟩⟩))
        simp only [φ0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, LinearMap.zero_apply] at h2
        exact ht0 (hιRx_inj (by simpa using h2))
      have hrange_Rx : LinearMap.range φ0 ≤ Ideal.span ({x} : Set R) := by
        rintro _ ⟨q, rfl⟩
        obtain ⟨t, ht⟩ := (eqvM0.symm (eγ0 q)).property
        change (eqvM0.symm (eγ0 q)).val ∈ Ideal.span ({x} : Set R)
        rw [← ht]
        exact (T0.subtype t).property
      by_cases hγ0A : γ0 ∈ A b
      · have hSAc :
            ∀ T ∈ SAc, IsSimpleModule R T ∧ ∀ ψ : (R ⧸ (rep γ0).val) →ₗ[R] T, ψ = 0 := by
          intro T hT
          rcases Set.mem_iUnion₂.mp hT with ⟨β, hβ, hTβ⟩
          have hne_β : β ≠ γ0 := fun heq ↦ hβ (heq ▸ hγ0A)
          exact ⟨hS_simple β T hTβ, hno_hom hne_β T hTβ⟩
        have := hW_simple γ0
        exact hφ0_ne (hom_eq_zero_of_range_le_sSup_simple SAc hSAc φ0
          (hrange_Rx.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxAc))))
      · have hSA :
            ∀ T ∈ SA, IsSimpleModule R T ∧ ∀ ψ : (R ⧸ (rep γ0).val) →ₗ[R] T, ψ = 0 := by
          intro T hT
          rcases Set.mem_iUnion₂.mp hT with ⟨α, hα, hTα⟩
          have hne_α : α ≠ γ0 := fun heq ↦ hγ0A (heq ▸ hα)
          exact ⟨hS_simple α T hTα, hno_hom hne_α T hTα⟩
        have := hW_simple γ0
        exact hφ0_ne (hom_eq_zero_of_range_le_sSup_simple SA hSA φ0
          (hrange_Rx.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxA))))
    let Zset : Set (Ideal R) := {K : Ideal R | NAc ≤ K ∧ Disjoint NA K}
    have hchain : ∀ c ⊆ Zset, IsChain (· ≤ ·) c → ∀ K0 ∈ c,
        ∃ ub ∈ Zset, ∀ K ∈ c, K ≤ ub := fun c hcS hch K0 hK0 ↦ by
      refine ⟨sSup c, ⟨le_trans (hcS hK0).1 (le_sSup hK0),
        Submodule.disjoint_def.mpr fun x hxNA hxsSup ↦ ?_⟩, fun _ hK ↦ le_sSup hK⟩
      obtain ⟨K, hKc, hxK⟩ :=
        (Submodule.mem_sSup_of_directed ⟨K0, hK0⟩ hch.directedOn).mp hxsSup
      exact Submodule.disjoint_def.mp (hcS hKc).2 x hxNA hxK
    obtain ⟨KA, _, hKA_max⟩ := zorn_le_nonempty₀ Zset hchain NAc ⟨le_rfl, hdisj_N⟩
    have hEss_NA : TauCeti.IsEssential (LinearMap.range (KA.mkQ.comp NA.subtype)) := by
      have hmax_all : Maximal (fun K : Ideal R ↦ Disjoint NA K) KA :=
        ⟨hKA_max.1.2, fun K hdisjK hKAK ↦
          hKA_max.2 ⟨le_trans hKA_max.1.1 hKAK, hdisjK⟩ hKAK⟩
      exact TauCeti.isEssential_range_mkQ_comp_subtype hmax_all
    obtain ⟨PA, hAG, hMod, fA, sA, nb, pb, hfA, hessA, _, hx0_eq, _, hU_idem⟩ :=
      exists_cep_matrix hCEP KA
    let _ := hAG
    let _ := hMod
    let Ub : Fin nb → Fin nb → R := fun i j ↦ sA (pb i) (pb j)
    refine ⟨nb, Ub, fun i j ↦ ?_, fun β hβ i j h hh ↦ ?_, fun α hα ↦ ?_⟩
    · -- `Ub i j - ∑ k, Ub i k * Ub k j ∈ I0`: its support is `∅`!
      have hzero_soc : ∀ α : Ω, ∀ h ∈ H α,
          h * (Ub i j - ∑ k : Fin nb, Ub i k * Ub k j) = 0 :=
        fun α h hh ↦ hU_idem i j h (hH_le_soc α hh)
      have hempty : supp (Ub i j - ∑ k : Fin nb, Ub i k * Ub k j) = ∅ := by
        ext α
        exact ⟨fun ⟨h, hh, hne0⟩ ↦ hne0 (hzero_soc α h hh), False.elim⟩
      change Cardinal.mk (supp _) < κ
      rw [hempty, Cardinal.mk_eq_zero]
      exact h0_lt_κ
    · -- For `β ∉ A b`, `H β` annihilates `PA`!
      have := hW_simple β
      have hSA_β : ∀ T ∈ SA, IsSimpleModule R T ∧ ∀ ψ : (R ⧸ (rep β).val) →ₗ[R] T, ψ = 0 := by
        intro T hT
        rcases Set.mem_iUnion₂.mp hT with ⟨α, hα, hTα⟩
        have hne_α : α ≠ β := fun heq ↦ hβ (heq ▸ hα)
        exact ⟨hS_simple α T hTα, hno_hom hne_α T hTα⟩
      have hNA_no_hom : ∀ ψ : (R ⧸ (rep β).val) →ₗ[R] NA, ψ = 0 := fun ψ ↦ by
        have h0 := hom_eq_zero_of_range_le_sSup_simple SA hSA_β (NA.subtype.comp ψ)
          (fun _ ⟨q, hq⟩ ↦ hq ▸ (ψ q).property)
        exact LinearMap.ext fun q ↦ NA.subtype_injective (LinearMap.congr_fun h0 q)
      have hPA_no_hom : ∀ ψ : (R ⧸ (rep β).val) →ₗ[R] PA, ψ = 0 := fun ψ ↦ by
        by_contra hψ_ne
        have hψ_inj : Function.Injective ψ :=
          LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker ψ)).resolve_right fun htop ↦
            hψ_ne (LinearMap.ext fun q ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
        let imgNA : Submodule R PA :=
          (LinearMap.range (KA.mkQ.comp NA.subtype)).map fA
        have hess_imgNA : TauCeti.IsEssential imgNA := by
          rw [TauCeti.isEssential_iff]
          intro K hK
          have hK_rf : LinearMap.range fA ⊓ K = ⊥ := by
            let Kpre : Submodule R (R ⧸ KA) := K.comap fA
            have h1 : LinearMap.range (KA.mkQ.comp NA.subtype) ⊓ Kpre = ⊥ := by
              refine le_bot_iff.mp ?_
              rintro q ⟨⟨n, hn⟩, hqK⟩
              subst hn
              have hmem : fA (KA.mkQ (NA.subtype n)) ∈ imgNA ⊓ K :=
                ⟨⟨KA.mkQ (NA.subtype n), ⟨n, rfl⟩, rfl⟩, hqK⟩
              rw [hK] at hmem
              exact hfA (by simpa using (Submodule.mem_bot R).mp hmem)
            have hKpre0 : Kpre = ⊥ := (TauCeti.isEssential_iff.mp hEss_NA) Kpre h1
            refine le_bot_iff.mp ?_
            rintro y ⟨⟨q, hq⟩, hyK⟩
            subst hq
            have hq0 : q ∈ Kpre := hyK
            rw [hKpre0] at hq0
            rw [(Submodule.mem_bot R).mp hq0, map_zero]
            exact Submodule.zero_mem _
          exact (TauCeti.isEssential_iff.mp hessA) K hK_rf
        have hrange_ne : LinearMap.range ψ ≠ ⊥ := fun hbot ↦ hψ_ne <|
          LinearMap.ext fun q ↦ (Submodule.mem_bot R).mp (hbot ▸ ⟨q, rfl⟩)
        have hmeet_ne : imgNA ⊓ LinearMap.range ψ ≠ ⊥ := fun h0 ↦
          hrange_ne ((TauCeti.isEssential_iff.mp hess_imgNA) _ h0)
        have : IsSimpleModule R (LinearMap.range ψ) :=
          IsSimpleModule.congr (LinearEquiv.ofInjective ψ hψ_inj).symm
        have hle_img : LinearMap.range ψ ≤ imgNA := by
          by_contra hnotle
          have hbot_sub : (imgNA.comap (LinearMap.range ψ).subtype) = ⊥ :=
            (eq_bot_or_eq_top (imgNA.comap (LinearMap.range ψ).subtype)).resolve_right fun htop ↦
              hnotle fun y hy ↦ by
                have hm : (⟨y, hy⟩ : LinearMap.range ψ) ∈
                    imgNA.comap (LinearMap.range ψ).subtype := htop ▸ Submodule.mem_top
                exact hm
          refine hmeet_ne (le_bot_iff.mp fun y ⟨hy1, hy2⟩ ↦ ?_)
          have hm : (⟨y, hy2⟩ : LinearMap.range ψ) ∈
              imgNA.comap (LinearMap.range ψ).subtype := hy1
          rw [hbot_sub] at hm
          exact (Submodule.mem_bot R).mpr (congrArg Subtype.val ((Submodule.mem_bot R).mp hm))
        let θ : NA →ₗ[R] PA := fA.comp (KA.mkQ.comp NA.subtype)
        have hθ_inj : Function.Injective θ := by
          rw [← LinearMap.ker_eq_bot]
          refine le_bot_iff.mp fun n hn ↦ ?_
          have hmk0 : KA.mkQ (NA.subtype n) = 0 := hfA (by simpa [θ] using hn)
          have hnKA : (n : R) ∈ KA := (Submodule.Quotient.mk_eq_zero KA).mp hmk0
          exact Subtype.ext (Submodule.disjoint_def.mp hKA_max.prop.2 n n.property hnKA)
        have hrange_θ : LinearMap.range θ = imgNA := by
          ext y
          simp [θ, imgNA]
        let eqvNA : NA ≃ₗ[R] imgNA :=
          (LinearEquiv.ofInjective θ hθ_inj).trans (LinearEquiv.ofEq _ _ hrange_θ)
        let ψ' : (R ⧸ (rep β).val) →ₗ[R] imgNA :=
          { toFun := fun q ↦ ⟨ψ q, hle_img ⟨q, rfl⟩⟩
            map_add' := fun x y ↦ Subtype.ext (ψ.map_add x y)
            map_smul' := fun r x ↦ Subtype.ext (ψ.map_smul r x) }
        have h0 := hNA_no_hom (eqvNA.symm.toLinearMap.comp ψ')
        refine hψ_ne (LinearMap.ext fun q ↦ ?_)
        have h1 : eqvNA ((eqvNA.symm.toLinearMap.comp ψ') q) = 0 := by simp [h0]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eqvNA.apply_symm_apply] at h1
        exact congrArg Subtype.val h1
      have hHβ_zero : H β ≤
          { carrier := {r : R | r • pb i = 0}
            add_mem' := fun {a c} ha hc ↦ by
              dsimp at *
              rw [add_smul, ha, hc, add_zero]
            zero_mem' := zero_smul R (pb i)
            smul_mem' := fun a {c} hc ↦ by
              dsimp at *
              rw [mul_smul, hc, smul_zero] } := by
        refine sSup_le fun T ⟨e⟩ t ht ↦ ?_
        let ψ : (R ⧸ (rep β).val) →ₗ[R] PA :=
          (LinearMap.toSpanSingleton R PA (pb i)).comp (T.subtype.comp e.toLinearMap)
        obtain ⟨q, hq⟩ := e.surjective ⟨t, ht⟩
        have hz := LinearMap.congr_fun (hPA_no_hom ψ) q
        simpa [ψ, hq] using hz
      have hsmul0 : h • pb i = 0 := hHβ_zero hh
      have hs0 := congrArg (fun z : PA ↦ sA z (pb j)) hsmul0
      simpa [Ub, smul_eq_mul] using hs0
    · -- For `α ∈ A b`, pick `0 ≠ h0 ∈ H α ≤ NA`, then `h0 ∉ KA`, so `h0 • x0 ≠ 0`.
      obtain ⟨h0, hh0, hh0_ne⟩ := (Submodule.ne_bot_iff _).mp (hH_ne_bot α)
      have hle_NA : H α ≤ NA :=
        sSup_le fun T hT ↦ le_sSup (Set.mem_iUnion₂.mpr ⟨α, hα, hT⟩)
      have hh0_NA : h0 ∈ NA := hle_NA hh0
      have hh0_notKA : h0 ∉ KA := fun hKA ↦
        hh0_ne (Submodule.disjoint_def.mp hKA_max.prop.2 h0 hh0_NA hKA)
      have hhx0_ne : h0 • fA (Submodule.Quotient.mk 1) ≠ 0 := fun h0_eq ↦ by
        have hmk : fA (Submodule.Quotient.mk h0) = 0 := by
          have h1 : (Submodule.Quotient.mk h0 : R ⧸ KA) = h0 • Submodule.Quotient.mk 1 := by
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
          rw [h1, fA.map_smul, h0_eq]
        exact hh0_notKA ((Submodule.Quotient.mk_eq_zero KA).mp (hfA (by simpa using hmk)))
      let c' : Fin nb → R := fun i ↦ h0 * sA (fA (Submodule.Quotient.mk 1)) (pb i)
      have hc'_sum : h0 • fA (Submodule.Quotient.mk 1) = ∑ i : Fin nb, c' i • pb i := by
        conv_lhs => rw [hx0_eq]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
      have hc'_ne : ∃ j : Fin nb, c' j ≠ 0 := by
        by_contra hall0
        push Not at hall0
        apply hhx0_ne
        rw [hc'_sum]
        simp [hall0]
      obtain ⟨j0, hj0⟩ := hc'_ne
      have hc'_rel : c' j0 = ∑ i : Fin nb, c' i * Ub i j0 := by
        have h1 := congrArg ((FunLike.evalLinearMap R (PA →₀ R) (pb j0)).comp sA) hc'_sum
        simp only [LinearMap.comp_apply, FunLike.evalLinearMap_apply, map_sum, map_smul,
          smul_eq_mul] at h1
        exact h1
      by_contra hno_ij
      push Not at hno_ij
      apply hj0
      rw [hc'_rel]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact hno_ij i j0 (c' i) (hH_mul_right α hh0 _)
  choose nb Ub hUb_idem hUb_out hUb_in using hbranch
  have hUb_ne : ∀ b : B, ∃ i j : Fin (nb b), Ub b i j ∉ I0 := fun b ↦ by
    by_contra hall_in
    push Not at hall_in
    let Idx : Type u := ULift.{u} (Fin (nb b) × Fin (nb b))
    have hsub_Ab : A b ⊆ ⋃ p : Idx, supp (Ub b p.down.1 p.down.2) := by
      intro α hα
      obtain ⟨i, j, h, hh, hne0⟩ := hUb_in b α hα
      exact Set.mem_iUnion.mpr ⟨ULift.up (i, j), h, hh, hne0⟩
    have hlt_κ : Cardinal.mk (A b) < κ := by
      refine (Cardinal.mk_le_mk_of_subset hsub_Ab).trans_lt ?_
      refine (Cardinal.mk_iUnion_le _).trans_lt ?_
      have hcard_idx : Cardinal.mk Idx < Cardinal.aleph0 :=
        Cardinal.mk_lt_aleph0 _
      have hsup_lt : ∀ p : Idx,
          Cardinal.mk (supp (Ub b p.down.1 p.down.2)) < κ := fun p ↦ hall_in p.down.1 p.down.2
      by_cases hne_idx : Nonempty Idx
      · obtain ⟨p_max, hp_max⟩ := Finite.exists_max
          (fun p : Idx ↦ Cardinal.mk (supp (Ub b p.down.1 p.down.2)))
        let μ_max := Cardinal.mk (supp (Ub b p_max.down.1 p_max.down.2))
        have hsup_le : (⨆ p : Idx, Cardinal.mk (supp (Ub b p.down.1 p.down.2))) ≤ μ_max :=
          ciSup_le hp_max
        refine (mul_le_mul_right hsup_le (Cardinal.mk Idx)).trans_lt ?_
        exact Cardinal.mul_lt_of_lt hκ_inf (hcard_idx.trans_le hκ_inf) (hsup_lt p_max)
      · rw [not_nonempty_iff] at hne_idx
        rw [Cardinal.mk_eq_zero, zero_mul]
        exact h0_lt_κ
    exact lt_irrefl κ (hAb_eq b ▸ hlt_κ)
  have hUb_orth : ∀ {b₁ b₂ : B}, b₁ ≠ b₂ →
      ∀ (i₁ j₁ : Fin (nb b₁)) (i₂ j₂ : Fin (nb b₂)) (r : R),
        Ub b₁ i₁ j₁ * r * Ub b₂ i₂ j₂ ∈ I0 := by
    intro b₁ b₂ hne i₁ j₁ i₂ j₂ r
    have hsub_inter : supp (Ub b₁ i₁ j₁ * r * Ub b₂ i₂ j₂) ⊆ A b₁ ∩ A b₂ := by
      rintro α ⟨h, hh, hne0⟩
      refine ⟨by_contra fun hnot1 ↦ hne0 ?_, by_contra fun hnot2 ↦ hne0 ?_⟩
      · rw [← mul_assoc, ← mul_assoc, hUb_out b₁ α hnot1 i₁ j₁ h hh, zero_mul, zero_mul]
      · have hh' : h * Ub b₁ i₁ j₁ * r ∈ H α :=
          hH_mul_right α (hH_mul_right α hh (Ub b₁ i₁ j₁)) r
        have hassoc : h * (Ub b₁ i₁ j₁ * r * Ub b₂ i₂ j₂) =
            (h * Ub b₁ i₁ j₁ * r) * Ub b₂ i₂ j₂ := by simp only [mul_assoc]
        rw [hassoc, hUb_out b₂ α hnot2 i₂ j₂ _ hh']
    exact (Cardinal.mk_le_mk_of_subset hsub_inter).trans_lt (hAb_inter b₁ b₂ hne)
  obtain ⟨M', hM'_max, hM'_inj⟩ :=
    exists_maximal_family_of_idempotent_matrices I0 nb Ub hUb_idem hUb_ne hUb_orth
  let fB : B → Ω := fun b ↦ Quotient.mk s ⟨M' b, (hM'_max b).1⟩
  have hfB_inj : Function.Injective fB := fun b₁ b₂ h ↦
    hM'_inj b₁ b₂ (Quotient.exact h)
  exact not_le_of_gt hμ_lt_B (Cardinal.mk_le_of_injective hfB_inj)

/-- In a left CEP ring, every element annihilating `TauCeti.socle R R` on the right belongs to
`Ring.jacobson R`. -/
theorem rightAnnihilator_socle_le_jacobson_of_isLeftCEPRing {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) {z : R}
    (hz : ∀ s ∈ TauCeti.socle R R, s * z = 0) :
    z ∈ Ring.jacobson R := by
  classical
  obtain ⟨m, M, hM_max, hM_inj, hM_all⟩ :=
    exists_finite_simple_representatives_of_isLeftCEPRing hCEP
  let Zr : Ideal R :=
    { carrier := {w : R | ∀ s ∈ TauCeti.socle R R, s * w = 0}
      add_mem' := fun {a b} ha hb s hs ↦ by rw [mul_add, ha s hs, hb s hs, add_zero]
      zero_mem' := fun s _ ↦ mul_zero s
      smul_mem' := fun r {w} hw s hs ↦ by
        rw [smul_eq_mul, ← mul_assoc]
        exact hw (s * r) (socle_mul_right_mem hs r) }
  have : Zr.IsTwoSided := ⟨fun {_} r hw s hs ↦ by rw [← mul_assoc, hw s hs, zero_mul]⟩
  have hW_simple : ∀ i : Fin m, IsSimpleModule R (R ⧸ M i) := fun i ↦
    isSimpleModule_iff_quot_maximal.mpr ⟨M i, hM_max i, ⟨Submodule.quotEquivOfEq _ _ rfl⟩⟩
  have hcep_i := fun i : Fin m ↦ exists_cep_matrix hCEP (M i)
  choose P hAG hMod f s n p hf hess _ hx0_eq hp_ne hU_idem using hcep_i
  let _ := hAG
  let _ := hMod
  let U : ∀ i : Fin m, Fin (n i) → Fin (n i) → R := fun i a b ↦ s i (p i a) (p i b)
  have hU_Zr_idem : ∀ (i : Fin m) (a b : Fin (n i)),
      U i a b - ∑ k : Fin (n i), U i a k * U i k b ∈ Zr :=
    fun i a b t ht ↦ hU_idem i a b t ht
  have hU_ne : ∀ i : Fin m, ∃ a b : Fin (n i), U i a b ∉ Zr := fun i ↦ by
    by_contra hall_in
    push Not at hall_in
    have := hW_simple i
    have : IsSimpleModule R (LinearMap.range (f i)) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective (f i) (hf i)).symm
    let w_i : P i := f i (Submodule.Quotient.mk 1)
    have hw_ne : w_i ≠ 0 := fun h0 ↦
      (hM_max i).ne_top (Ideal.eq_top_of_isUnit_mem (M i)
        ((Submodule.Quotient.mk_eq_zero (M i)).mp ((hf i) (by simpa [w_i] using h0))) isUnit_one)
    have hw_soc : w_i ∈ TauCeti.socle R (P i) :=
      TauCeti.le_socle ‹IsSimpleModule R (LinearMap.range (f i))› ⟨Submodule.Quotient.mk 1, rfl⟩
    let c : Fin (n i) → R := fun a ↦ s i w_i (p i a)
    have hc_soc : ∀ a : Fin (n i), c a ∈ TauCeti.socle R R := fun a ↦
      TauCeti.map_socle_le ((FunLike.evalLinearMap R (P i →₀ R) (p i a)).comp (s i))
        ⟨w_i, hw_soc, rfl⟩
    have hc_rel : ∀ b : Fin (n i), c b = ∑ a : Fin (n i), c a * U i a b := fun b ↦ by
      have h1 := congrArg ((FunLike.evalLinearMap R (P i →₀ R) (p i b)).comp (s i)) (hx0_eq i)
      simp only [LinearMap.comp_apply, FunLike.evalLinearMap_apply, map_sum, map_smul,
        smul_eq_mul] at h1
      exact h1
    have hc0 : ∀ b : Fin (n i), c b = 0 := fun b ↦ by
      rw [hc_rel b]
      exact Finset.sum_eq_zero fun a _ ↦ hall_in a b (c a) (hc_soc a)
    apply hw_ne
    change f i (Submodule.Quotient.mk 1) = 0
    rw [hx0_eq i]
    exact Finset.sum_eq_zero fun a _ ↦ by
      change c a • p i a = 0
      rw [hc0 a, zero_smul]
  have hU_orth : ∀ {i₁ i₂ : Fin m}, i₁ ≠ i₂ →
      ∀ (a₁ b₁ : Fin (n i₁)) (a₂ b₂ : Fin (n i₂)) (r : R),
        U i₁ a₁ b₁ * r * U i₂ a₂ b₂ ∈ Zr := by
    intro i₁ i₂ hne a₁ b₁ a₂ b₂ r
    let Φ : P i₁ →ₗ[R] R :=
      (LinearMap.mulRight R (r * U i₂ a₂ b₂)).comp
        ((FunLike.evalLinearMap R (P i₁ →₀ R) (p i₁ b₁)).comp (s i₁))
    have hker_le : LinearMap.range (f i₁) ≤ LinearMap.ker Φ := by
      rintro _ ⟨q, rfl⟩
      let ψ : (R ⧸ M i₁) →ₗ[R] P i₂ :=
        (LinearMap.toSpanSingleton R (P i₂) (p i₂ a₂)).comp
          ((LinearMap.mulRight R r).comp
            (((FunLike.evalLinearMap R (P i₁ →₀ R) (p i₁ b₁)).comp (s i₁)).comp (f i₁)))
      have hψ0 : ψ = 0 := by
        by_contra hψ_ne
        have := hW_simple i₁
        have := hW_simple i₂
        have hψ_inj : Function.Injective ψ :=
          LinearMap.ker_eq_bot.mp ((eq_bot_or_eq_top (LinearMap.ker ψ)).resolve_right fun htop ↦
            hψ_ne (LinearMap.ext fun q' ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
        have hrange_ne : LinearMap.range ψ ≠ ⊥ := fun hbot ↦ hψ_ne <|
          LinearMap.ext fun q' ↦ (Submodule.mem_bot R).mp (hbot ▸ ⟨q', rfl⟩)
        have hmeet_ne : LinearMap.range (f i₂) ⊓ LinearMap.range ψ ≠ ⊥ := fun h0 ↦
          hrange_ne ((TauCeti.isEssential_iff.mp (hess i₂)) _ h0)
        have : IsSimpleModule R (LinearMap.range ψ) :=
          IsSimpleModule.congr (LinearEquiv.ofInjective ψ hψ_inj).symm
        have : IsSimpleModule R (LinearMap.range (f i₂)) :=
          IsSimpleModule.congr (LinearEquiv.ofInjective (f i₂) (hf i₂)).symm
        have hle_f2 : LinearMap.range ψ ≤ LinearMap.range (f i₂) := by
          by_contra hnotle
          have hbot_sub : (LinearMap.range (f i₂)).comap (LinearMap.range ψ).subtype = ⊥ :=
            (eq_bot_or_eq_top _).resolve_right fun htop ↦ hnotle fun y hy ↦ by
              have hm : (⟨y, hy⟩ : LinearMap.range ψ) ∈
                  (LinearMap.range (f i₂)).comap (LinearMap.range ψ).subtype :=
                htop ▸ Submodule.mem_top
              exact hm
          refine hmeet_ne (le_bot_iff.mp fun y ⟨hy1, hy2⟩ ↦ ?_)
          have hm : (⟨y, hy2⟩ : LinearMap.range ψ) ∈
              (LinearMap.range (f i₂)).comap (LinearMap.range ψ).subtype := hy1
          rw [hbot_sub] at hm
          exact (Submodule.mem_bot R).mpr (congrArg Subtype.val ((Submodule.mem_bot R).mp hm))
        have heq_f2 : LinearMap.range ψ = LinearMap.range (f i₂) := by
          let sub : Submodule R (LinearMap.range (f i₂)) :=
            (LinearMap.range ψ).comap (LinearMap.range (f i₂)).subtype
          rcases eq_bot_or_eq_top sub with hbot | htop
          · exfalso
            obtain ⟨y, ⟨hyf2, hyψ⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp hmeet_ne
            have hm : (⟨y, hyf2⟩ : LinearMap.range (f i₂)) ∈ sub := hyψ
            rw [hbot] at hm
            exact hy0 (congrArg Subtype.val ((Submodule.mem_bot R).mp hm))
          · refine le_antisymm hle_f2 fun y hy ↦ ?_
            have hm : (⟨y, hy⟩ : LinearMap.range (f i₂)) ∈ sub := htop ▸ Submodule.mem_top
            exact hm
        let eqv12 : (R ⧸ M i₁) ≃ₗ[R] (R ⧸ M i₂) :=
          (LinearEquiv.ofInjective ψ hψ_inj).trans
            ((LinearEquiv.ofEq _ _ heq_f2).trans
              (LinearEquiv.ofInjective (f i₂) (hf i₂)).symm)
        exact hne (hM_inj i₁ i₂ ⟨eqv12⟩)
      have hz := congrArg ((FunLike.evalLinearMap R (P i₂ →₀ R) (p i₂ b₂)).comp (s i₂))
        (LinearMap.congr_fun hψ0 q)
      simp only [ψ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.mulRight_apply,
        FunLike.evalLinearMap_apply, LinearMap.zero_apply, map_zero, map_smul, smul_eq_mul] at hz
      rw [LinearMap.mem_ker]
      simpa [Φ, U, mul_assoc] using hz
    have hess_ker : TauCeti.IsEssential (LinearMap.ker Φ) := by
      rw [TauCeti.isEssential_iff]
      intro K hK
      exact (TauCeti.isEssential_iff.mp (hess i₁)) K
        (le_bot_iff.mp (hK ▸ inf_le_inf_right K hker_le))
    intro t ht
    simpa [Φ, U, mul_assoc] using socle_mul_eq_zero_of_ker_isEssential Φ hess_ker (p i₁ a₁) t ht
  obtain ⟨M', hM'_max, hM'_inj⟩ :=
    exists_maximal_family_of_idempotent_matrices Zr n U hU_Zr_idem hU_ne hU_orth
  have hex_idx : ∀ i : Fin m, ∃ j : Fin m, Nonempty ((R ⧸ M' i) ≃ₗ[R] (R ⧸ M j)) :=
    fun i ↦ hM_all (M' i) (hM'_max i).1
  choose σ hσ using hex_idx
  have hσ_inj : Function.Injective σ := fun i₁ i₂ h ↦ by
    obtain ⟨e₁⟩ := hσ i₁
    obtain ⟨e₂⟩ := hσ i₂
    rw [h] at e₁
    exact hM'_inj i₁ i₂ ⟨e₁.trans e₂.symm⟩
  have hσ_surj : Function.Surjective σ := Finite.surjective_of_injective hσ_inj
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  by_contra hno
  have hspan_ne : Ideal.span ({1 + y * z} : Set R) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ Ideal.span ({1 + y * z} : Set R) := htop ▸ Submodule.mem_top
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h1
    refine hno ⟨w, Ideal.mem_bot.mpr ?_⟩
    have hexp : w * y * z + w - 1 = w * (1 + y * z) - 1 := by
      rw [mul_add, mul_one, mul_assoc, add_comm (w * (y * z)) w]
    rw [hexp, hw, sub_self]
  obtain ⟨N, hN_max, hleN⟩ := Ideal.exists_le_maximal _ hspan_ne
  obtain ⟨j, ⟨eNj⟩⟩ := hM_all N hN_max
  obtain ⟨i, rfl⟩ := hσ_surj j
  obtain ⟨eM'⟩ := hσ i
  let eqvNM' : (R ⧸ N) ≃ₗ[R] (R ⧸ M' i) := eNj.trans eM'.symm
  obtain ⟨r0, hr0⟩ := Submodule.Quotient.mk_surjective (M' i) (eqvNM' (Submodule.Quotient.mk 1))
  have hyz_Zr : y * z ∈ Zr := Zr.smul_mem y hz
  have hyzr0_Zr : y * z * r0 ∈ Zr := Ideal.mul_mem_right r0 Zr hyz_Zr
  have hyz_mk0 : (y * z) • (Submodule.Quotient.mk 1 : R ⧸ N) = 0 := by
    apply eqvNM'.injective
    rw [map_zero, eqvNM'.map_smul, ← hr0, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      Submodule.Quotient.mk_eq_zero]
    exact (hM'_max i).2 (by simpa [mul_assoc] using hyzr0_Zr)
  have h1N : (1 : R) ∈ N := by
    have hmem1 : 1 + y * z ∈ N := hleN (Ideal.mem_span_singleton_self _)
    have hmem2 : y * z ∈ N := (Submodule.Quotient.mk_eq_zero N).mp (by
      simpa [← Submodule.Quotient.mk_smul] using hyz_mk0)
    have hsub := N.sub_mem hmem1 hmem2
    simpa using hsub
  exact hN_max.ne_top (Ideal.eq_top_of_isUnit_mem N h1N isUnit_one)

/-- Every left CEP ring is left semiartinian (`PaperLib.Module.IsSemiartinian R R`). -/
theorem isSemiartinian_of_isLeftCEPRing {R : Type u} [Ring R]
    (hCEP : IsLeftCEPRing R) : PaperLib.Module.IsSemiartinian R R where
  socle_quotient_ne_bot I hI := by
    classical
    obtain ⟨P, hAG, hMod, f, s, n, p, hf, hess, _, hx0_eq, _, _⟩ := exists_cep_matrix hCEP I
    let _ := hAG
    let _ := hMod
    let x0 : P := f (Submodule.Quotient.mk 1)
    have hx0 : x0 ≠ 0 := fun h0 ↦
      hI (Ideal.eq_top_of_isUnit_mem I
        ((Submodule.Quotient.mk_eq_zero I).mp (hf (by simpa [x0] using h0))) isUnit_one)
    let c : Fin n → R := fun i ↦ s x0 (p i)
    let U : Fin n → Fin n → R := fun i j ↦ s (p i) (p j)
    have hc_rel : ∀ k : Fin n, c k = ∑ i : Fin n, c i * U i k := fun k ↦ by
      have h1 := congrArg ((FunLike.evalLinearMap R (P →₀ R) (p k)).comp s) hx0_eq
      simp only [LinearMap.comp_apply, FunLike.evalLinearMap_apply, map_sum, map_smul,
        smul_eq_mul] at h1
      exact h1
    have hc_ne : c ≠ 0 := fun hc0 ↦ hx0 <| by
      change f (Submodule.Quotient.mk 1) = 0
      rw [hx0_eq]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hci : c i = 0 := congrFun hc0 i
        change c i • p i = 0
        rw [hci, zero_smul]
    have hnotJ : ¬ ∀ i j : Fin n, U i j ∈ Ring.jacobson R :=
      fun hall ↦ hc_ne (eq_zero_of_sum_mul_mem_jacobson c U hall hc_rel)
    push Not at hnotJ
    obtain ⟨i0, j0, hij0⟩ := hnotJ
    have hnotZr : ¬ ∀ t ∈ TauCeti.socle R R, t * U i0 j0 = 0 :=
      fun hall ↦ hij0 (rightAnnihilator_socle_le_jacobson_of_isLeftCEPRing hCEP hall)
    push Not at hnotZr
    obtain ⟨t0, ht0_soc, ht0_ne⟩ := hnotZr
    have htp_ne : t0 • p i0 ≠ 0 := fun h0 ↦ ht0_ne <| by
      have h1 := congrArg (fun z : P ↦ s z (p j0)) h0
      simpa [U, smul_eq_mul] using h1
    have htp_soc : t0 • p i0 ∈ TauCeti.socle R P :=
      TauCeti.map_socle_le (LinearMap.toSpanSingleton R P (p i0)) ⟨t0, ht0_soc, rfl⟩
    have hsocP_ne : TauCeti.socle R P ≠ ⊥ := fun hbot ↦
      htp_ne ((Submodule.mem_bot R).mp (hbot ▸ htp_soc))
    have hmeet_ne : LinearMap.range f ⊓ TauCeti.socle R P ≠ ⊥ := fun h0 ↦
      hsocP_ne ((TauCeti.isEssential_iff.mp hess) _ h0)
    obtain ⟨y, ⟨⟨q, rfl⟩, hySoc⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp hmeet_ne
    have hq_soc : q ∈ TauCeti.socle R (R ⧸ I) := by
      let eqvRange : (R ⧸ I) ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
      have hmem_range : (⟨f q, ⟨q, rfl⟩⟩ : LinearMap.range f) ∈
          (TauCeti.socle R P).comap (LinearMap.range f).subtype := hySoc
      rw [TauCeti.comap_subtype_socle] at hmem_range
      have hmap := TauCeti.socle_map_equiv eqvRange.symm
      rw [← hmap]
      exact ⟨⟨f q, ⟨q, rfl⟩⟩, hmem_range, eqvRange.symm_apply_apply q⟩
    intro hsocQ_bot
    rw [hsocQ_bot] at hq_soc
    exact hy0 (by rw [(Submodule.mem_bot R).mp hq_soc, map_zero])

end Ring

end
