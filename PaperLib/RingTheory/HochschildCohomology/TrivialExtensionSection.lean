module

public import PaperLib.RingTheory.HochschildCohomology.LowDegree
public import PaperLib.RingTheory.HochschildCohomology.Retraction
public import PaperLib.RingTheory.HochschildCohomology.TrivialExtension

/-!
# Hochschild Cochain Section and Cohomological Surjectivity for Trivial Extensions

This module constructs the explicit `R`-linear cochain section
`RingTheory.TrivialExtension.cochainSection R Λ n` of `HochschildCochain.retractMap`, proves
that it is a chain map commuting with `hochschildCoboundaryDeg`, and deduces surjectivity of
`cohomologyRetractHom` and `cohomologyRetractModNilHom` from `HH^*(TrivialExtension R Λ)` to
`HH^*(Λ)` over any commutative ring `R`, together with transfer of non-finite-generation modulo
nilpotence and concrete witnesses over `ℚ` and `Matrix (Fin 2) (Fin 2) ℚ`.

## Main definitions

* `RingTheory.TrivialExtension.rotInsert`: cyclic insertion into an `n`-tuple.
* `RingTheory.TrivialExtension.cochainSection`: explicit `R`-linear cochain section of
  `HochschildCochain.retractMap (fstHom R Λ) (inlAlgHom R Λ) n`.

## Main results

* `RingTheory.TrivialExtension.retractMap_cochainSection`,
  `RingTheory.TrivialExtension.hochschildCoboundaryDeg_cochainSection`: cochain section and
  coboundary compatibility.
* `RingTheory.TrivialExtension.cohomologyRetractHom_trivialExtension_surjective`,
  `RingTheory.TrivialExtension.cohomologyRetractDegHom_trivialExtension_surjective`,
  `RingTheory.TrivialExtension.cohomologyRetractModNilHom_trivialExtension_surjective`,
  `RingTheory.TrivialExtension.not_finiteType_trivialExtension_modNil_of_not_finiteType`:
  surjectivity on Hochschild cohomology and non-finite-generation transfer.
* `RingTheory.TrivialExtension.trivialExtension_rat_witness`,
  `RingTheory.TrivialExtension.trivialExtension_matrix_two_rat_witness`: concrete finite-dimensional
  symmetric Frobenius witnesses.

## References

* I. Assem, M. A. Gatica, R. Schiffler, and R. Taillefer, *Hochschild cohomology of relation
  extension algebras*, J. Pure Appl. Algebra 220 (2016), no. 7, 2471--2499.
* Kai Wang, Guodong Zhou, *A Symmetric Counterexample to the Snashall--Solberg Conjecture*,
  arXiv:2608.17706 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace RingTheory

namespace TrivialExtension

section RotInsert

variable {Λ : Type*}

/-- Cyclic insertion of `x` at slot `k` into an `n`-tuple `a`, producing the tuple
`(a_{k+1}, …, a_{n-1}, x, a_0, …, a_{k-1})`. -/
@[expose] def rotInsert {n : ℕ} (k : Fin n) (x : Λ) (a : Fin n → Λ) : Fin n → Λ :=
  fun j ↦
    if h₁ : (j : ℕ) + (k : ℕ) + 1 < n then a ⟨j + k + 1, h₁⟩
    else if _ : (j : ℕ) + (k : ℕ) + 1 = n then x
    else a ⟨j + k - n, by omega⟩

private def rotIdx {n : ℕ} (k r : Fin n) (hr : r ≠ k) : Fin n :=
  ⟨if (k : ℕ) < (r : ℕ) then (r : ℕ) - (k : ℕ) - 1 else n + (r : ℕ) - (k : ℕ), by
    have hrk : (r : ℕ) ≠ (k : ℕ) := fun h ↦ hr (Fin.ext h)
    have := k.isLt; have := r.isLt
    by_cases h : (k : ℕ) < (r : ℕ) <;> simp only [h, ↓reduceIte] <;> omega⟩

@[simp] theorem rotInsert_rotSlot {n : ℕ} (k : Fin n) (x : Λ) (a : Fin n → Λ) :
    rotInsert k x a ⟨n - 1 - (k : ℕ), by have := k.isLt; omega⟩ = x := by
  have := k.isLt; simp only [rotInsert]; split_ifs <;> first | rfl | omega

private theorem rotInsert_update_rotSlot {n : ℕ} (k : Fin n) (x y : Λ) (a : Fin n → Λ) :
    Function.update (rotInsert k x a) ⟨n - 1 - (k : ℕ), by have := k.isLt; omega⟩ y =
      rotInsert k y a := by
  funext j; have := k.isLt; by_cases hj : j = ⟨n - 1 - (k : ℕ), by omega⟩
  · subst hj; simp
  · rw [Function.update_of_ne hj]; by_cases h₁ : (j : ℕ) + (k : ℕ) + 1 < n
    · simp only [rotInsert, h₁, ↓reduceDIte]
    · by_cases h₂ : (j : ℕ) + (k : ℕ) + 1 = n
      · exfalso; exact hj (Fin.ext (by dsimp; omega))
      · simp only [rotInsert, h₁, h₂, ↓reduceDIte]

@[simp] theorem rotInsert_update_self {n : ℕ} (k : Fin n) (x y : Λ) (a : Fin n → Λ) :
    rotInsert k x (Function.update a k y) = rotInsert k x a := by
  funext j; have := j.isLt; have := k.isLt; simp only [rotInsert]; split_ifs
  · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  · rfl
  · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]

private theorem rotInsert_rotIdx {n : ℕ} (k r : Fin n) (hr : r ≠ k) (x : Λ) (a : Fin n → Λ) :
    rotInsert k x a (rotIdx k r hr) = a r := by
  have hrk : (r : ℕ) ≠ (k : ℕ) := fun h ↦ hr (Fin.ext h); have := k.isLt; have := r.isLt
  by_cases h : (k : ℕ) < (r : ℕ) <;> (simp only [rotInsert, rotIdx, h, ↓reduceIte]; split_ifs <;>
    first | (congr 1; exact Fin.ext (by dsimp; omega)) | omega)

private theorem rotInsert_update_ne {n : ℕ} (k r : Fin n) (hr : r ≠ k) (x y : Λ) (a : Fin n → Λ) :
    rotInsert k x (Function.update a r y) =
      Function.update (rotInsert k x a) (rotIdx k r hr) y := by
  have hrk : (r : ℕ) ≠ (k : ℕ) := fun h ↦ hr (Fin.ext h)
  funext j; by_cases hj : j = rotIdx k r hr
  · subst hj; rw [Function.update_self, rotInsert_rotIdx k r hr, Function.update_self]
  · rw [Function.update_of_ne hj]
    have hjval : (j : ℕ) ≠ (if (k : ℕ) < (r : ℕ) then (r : ℕ) - (k : ℕ) - 1
        else n + (r : ℕ) - (k : ℕ)) := fun h ↦ hj (Fin.ext h)
    have := j.isLt; have := r.isLt; simp only [rotInsert]; split_ifs <;> try rfl
    · rw [Function.update_of_ne fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; split_ifs at hjval <;> omega]
    · rw [Function.update_of_ne fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; split_ifs at hjval <;> omega]

private theorem rotInsert_zero {m : ℕ} {k : Fin (m + 2)} (hk2 : (k : ℕ) < m + 1) (x : Λ)
    (a : Fin (m + 2) → Λ) : rotInsert k x a 0 = a ⟨(k : ℕ) + 1, by omega⟩ := by
  simp only [rotInsert, Fin.val_zero, zero_add]
  split_ifs <;> first | exact congrArg a (Fin.ext (by omega)) | omega

private theorem rotInsert_last {m : ℕ} {k : Fin (m + 2)} (hk1 : 0 < (k : ℕ)) (x : Λ)
    (a : Fin (m + 2) → Λ) :
    rotInsert k x a (Fin.last (m + 1)) = a ⟨(k : ℕ) - 1, by omega⟩ := by
  have := k.isLt; simp only [rotInsert, Fin.val_last]
  split_ifs <;> first | exact congrArg a (Fin.ext (by simp; omega)) | omega

private theorem rotInsert_tail_of_agree {m : ℕ} {k : Fin (m + 2)} (hk2 : (k : ℕ) < m + 1)
    (x : Λ) (a : Fin (m + 2) → Λ) (b : Fin (m + 1) → Λ)
    (hlt : ∀ i : Fin (m + 1), (i : ℕ) < (k : ℕ) → b i = a i.castSucc)
    (hgt : ∀ i : Fin (m + 1), (k : ℕ) < (i : ℕ) → b i = a i.succ) :
    rotInsert ⟨(k : ℕ), hk2⟩ x b = Fin.tail (rotInsert k x a) := by
  funext r; have := r.isLt; simp only [rotInsert, Fin.tail_def, Fin.val_succ]; split_ifs
  · exact (hgt _ (by dsimp; omega)).trans (congrArg a (Fin.ext (by simp; omega)))
  any_goals omega
  · rfl
  · exact (hlt _ (by dsimp; omega)).trans (congrArg a (Fin.ext (by simp; omega)))

private theorem rotInsert_init_of_agree {m : ℕ} {k : Fin (m + 2)} (hk1 : 0 < (k : ℕ))
    (x : Λ) (a : Fin (m + 2) → Λ) (b : Fin (m + 1) → Λ)
    (hlt : ∀ i : Fin (m + 1), (i : ℕ) < (k : ℕ) - 1 → b i = a i.castSucc)
    (hgt : ∀ i : Fin (m + 1), (k : ℕ) - 1 < (i : ℕ) → b i = a i.succ) :
    rotInsert ⟨(k : ℕ) - 1, by omega⟩ x b = Fin.init (rotInsert k x a) := by
  funext r; have := r.isLt; have := k.isLt; simp only [rotInsert, Fin.init_def, Fin.val_castSucc]
  split_ifs
  · exact (hgt _ (by dsimp; omega)).trans (congrArg a (Fin.ext (by simp; omega)))
  any_goals omega
  · rfl
  · exact (hlt _ (by dsimp; omega)).trans (congrArg a (Fin.ext (by simp; omega)))

private theorem rotInsert_contract_left {m : ℕ} {k : Fin (m + 2)} (hk1 : 0 < (k : ℕ))
    (x : Λ) (a : Fin (m + 2) → Λ) [Mul Λ] :
    rotInsert ⟨(k : ℕ) - 1, by omega⟩ (x * a 0) (Fin.tail a) =
      Fin.contractNth (⟨m + 1 - (k : ℕ), by omega⟩ : Fin (m + 1)).castSucc (· * ·)
        (rotInsert k x a) := by
  funext r; have := r.isLt; have := k.isLt
  rcases lt_trichotomy (r : ℕ) (m + 1 - (k : ℕ)) with hr | hr | hr
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.tail_def, Fin.val_castSucc]; split_ifs <;>
      first | exact congrArg a (Fin.ext (by simp; omega)) | omega
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.val_succ, Fin.val_castSucc]; split_ifs <;>
      first | exact congrArg (x * a ·) (Fin.ext (by simp; omega)) | omega
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.tail_def, Fin.val_succ]; split_ifs <;>
      first | exact congrArg a (Fin.ext (by simp; omega)) | omega

private theorem rotInsert_contract_right {m : ℕ} {k : Fin (m + 2)} (hk2 : (k : ℕ) < m + 1)
    (x : Λ) (a : Fin (m + 2) → Λ) [Mul Λ] :
    rotInsert ⟨(k : ℕ), hk2⟩ (a (Fin.last (m + 1)) * x) (Fin.init a) =
      Fin.contractNth (⟨m - (k : ℕ), by omega⟩ : Fin (m + 1)).castSucc (· * ·)
        (rotInsert k x a) := by
  funext r; have := r.isLt
  rcases lt_trichotomy (r : ℕ) (m - (k : ℕ)) with hr | hr | hr
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    rw [Nat.lt_sub_iff_add_lt] at hr
    have h₁ : (r : ℕ) + (k : ℕ) + 1 < m + 1 := by omega
    have h₂ : (r.castSucc : ℕ) + (k : ℕ) + 1 < m + 2 := by simp; omega
    simp only [rotInsert, Fin.init_def, h₁, h₂, ↓reduceDIte]; exact congrArg a (Fin.ext (by simp))
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.val_succ, Fin.val_castSucc]; split_ifs <;>
      first | exact congrArg (· * x) (congrArg a (Fin.ext (by simp; omega))) | omega
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.init_def, Fin.val_succ]; split_ifs <;>
      first | exact congrArg a (Fin.ext (by simp; omega)) | omega

private theorem rotInsert_contract_of_lt {m : ℕ} {k : Fin (m + 2)} {j : Fin (m + 1)}
    (hjk : (j : ℕ) + 1 < (k : ℕ)) (x : Λ) (a : Fin (m + 2) → Λ) [Mul Λ] :
    rotInsert ⟨(k : ℕ) - 1, by omega⟩ x (Fin.contractNth j.castSucc (· * ·) a) =
      Fin.contractNth (⟨(j : ℕ) + (m + 2 - (k : ℕ)), by omega⟩ : Fin (m + 1)).castSucc (· * ·)
        (rotInsert k x a) := by
  funext r; have := r.isLt; have := k.isLt; have := j.isLt
  rcases lt_trichotomy (r : ℕ) ((j : ℕ) + (m + 2 - (k : ℕ))) with hr | hr | hr
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.val_castSucc]; split_ifs <;> first
      | (rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
         exact congrArg a (Fin.ext (by simp; omega)))
      | rfl
      | (rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
         exact congrArg a (Fin.ext (by simp; omega)))
      | omega
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> try omega
    rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp; omega)]
    congr 1 <;> exact congrArg a (Fin.ext (by simp; omega))
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.val_succ]; split_ifs <;> first
      | (rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
         exact congrArg a (Fin.ext (by simp; omega)))
      | rfl
      | omega

private theorem rotInsert_contract_of_gt {m : ℕ} {k : Fin (m + 2)} {j : Fin (m + 1)}
    (hkj : (k : ℕ) < (j : ℕ)) (x : Λ) (a : Fin (m + 2) → Λ) [Mul Λ] :
    rotInsert ⟨(k : ℕ), by omega⟩ x (Fin.contractNth j.castSucc (· * ·) a) =
      Fin.contractNth (⟨(j : ℕ) - ((k : ℕ) + 1), by omega⟩ : Fin (m + 1)).castSucc (· * ·)
        (rotInsert k x a) := by
  funext r; have := r.isLt; have := k.isLt; have := j.isLt
  rcases lt_trichotomy (r : ℕ) ((j : ℕ) - ((k : ℕ) + 1)) with hr | hr | hr
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    rw [Nat.lt_sub_iff_add_lt] at hr
    have h₁ : (r : ℕ) + (k : ℕ) + 1 < m + 1 := by omega
    have h₂ : (r.castSucc : ℕ) + (k : ℕ) + 1 < m + 2 := by simp; omega
    simp only [rotInsert, h₁, h₂, ↓reduceDIte]
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]; exact congrArg a (Fin.ext (by simp))
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> try omega
    rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp; omega)]
    congr 1; exact congrArg a (Fin.ext (by simp; omega))
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hr)]
    simp only [rotInsert, Fin.val_succ]; split_ifs <;> first
      | (rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
         exact congrArg a (Fin.ext (by simp; omega)))
      | rfl
      | (rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)]
         exact congrArg a (Fin.ext (by simp; omega)))
      | omega

end RotInsert

section SectionMap

variable {R Λ : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]

private lemma fst_update_triv {n : ℕ} (u : Fin n → TrivialExtension R Λ) (r : Fin n)
    (z : TrivialExtension R Λ) :
    (fun i ↦ (Function.update u r z i).fst) = Function.update (fun i ↦ (u i).fst) r z.fst := by
  funext i; by_cases hi : i = r <;> simp [hi]

private def cochainSectionDual {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (u : Fin (m + 1) → TrivialExtension R Λ) : TrivialExtensionDual R Λ :=
  ⟨{ toFun := fun x ↦ ∑ k : Fin (m + 1),
        ((-1 : ℤ) ^ ((m + 1) * ((k : ℕ) + 1))) • (u k).snd (α (rotInsert k x fun i ↦ (u i).fst))
     map_add' := fun x y ↦ by
       rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
       rw [← smul_add, ← map_add]; congr 1
       have hxy := (rotInsert_update_rotSlot k x (x + y) (fun i ↦ (u i).fst)).symm
       have hx := rotInsert_update_rotSlot k x x (fun i ↦ (u i).fst)
       have hy := rotInsert_update_rotSlot k x y (fun i ↦ (u i).fst)
       rw [hxy, ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_add, hx, hy]
     map_smul' := fun r x ↦ by
       rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
       have hrx := (rotInsert_update_rotSlot k x (r • x) (fun i ↦ (u i).fst)).symm
       have hx := rotInsert_update_rotSlot k x x (fun i ↦ (u i).fst)
       rw [hrx, ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_smul,
         RingHom.id_apply, hx]
       change _ = r * ((-1 : ℤ) ^ ((m + 1) * ((k : ℕ) + 1))) • (u k).snd _
       rw [HochschildCochain.coe_toMultilinearMap, map_smul, smul_eq_mul, ← smul_eq_mul r _,
         smul_comm, smul_eq_mul] }⟩

private lemma cochainSectionDual_update_add {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (u : Fin (m + 1) → TrivialExtension R Λ) (r : Fin (m + 1)) (v w : TrivialExtension R Λ) :
    cochainSectionDual α (Function.update u r (v + w)) =
      cochainSectionDual α (Function.update u r v) +
        cochainSectionDual α (Function.update u r w) := by
  ext x; simp only [cochainSectionDual, TrivialExtensionDual.add_apply, TrivialExtensionDual.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fst_update_triv, fst_update_triv, fst_update_triv]; by_cases hkr : k = r
  · subst hkr; simp only [Function.update_self, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
      rotInsert_update_self, TrivialExtensionDual.add_apply, smul_add]
  · rw [Function.update_of_ne hkr, Function.update_of_ne hkr, Function.update_of_ne hkr,
      TrivSqZeroExt.fst_add, rotInsert_update_ne k r (Ne.symm hkr),
      rotInsert_update_ne k r (Ne.symm hkr), rotInsert_update_ne k r (Ne.symm hkr),
      ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_add, map_add, smul_add]

private lemma cochainSectionDual_update_smul {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (u : Fin (m + 1) → TrivialExtension R Λ) (r : Fin (m + 1)) (c : R)
    (v : TrivialExtension R Λ) : cochainSectionDual α (Function.update u r (c • v)) =
      c • cochainSectionDual α (Function.update u r v) := by
  ext x; simp only [cochainSectionDual, TrivialExtensionDual.scalar_smul_apply,
    TrivialExtensionDual.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fst_update_triv, fst_update_triv]; by_cases hkr : k = r
  · subst hkr; simp only [Function.update_self, TrivSqZeroExt.snd_smul, TrivSqZeroExt.fst_smul,
      rotInsert_update_self, TrivialExtensionDual.scalar_smul_apply]
    rw [← smul_eq_mul c _, smul_comm, smul_eq_mul]
  · rw [Function.update_of_ne hkr, Function.update_of_ne hkr, TrivSqZeroExt.fst_smul,
      rotInsert_update_ne k r (Ne.symm hkr), rotInsert_update_ne k r (Ne.symm hkr),
      ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_smul, RingHom.id_apply,
      HochschildCochain.coe_toMultilinearMap, map_smul, smul_eq_mul, ← smul_eq_mul c _,
      smul_comm, smul_eq_mul]

private def cochainSectionSucc (m : ℕ) (α : HochschildCochain R Λ (m + 1)) :
    HochschildCochain R (TrivialExtension R Λ) (m + 1) :=
  ⟨MultilinearMap.mk' (fun u ↦ (α fun i ↦ (u i).fst, cochainSectionDual α u))
    (fun u r v w ↦ TrivSqZeroExt.ext (by
      change α (fun i ↦ (Function.update u r (v + w) i).fst) =
        α (fun i ↦ (Function.update u r v i).fst) + α (fun i ↦ (Function.update u r w i).fst)
      rw [fst_update_triv, fst_update_triv, fst_update_triv, TrivSqZeroExt.fst_add,
        ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_add])
      (cochainSectionDual_update_add α u r v w))
    (fun u r c v ↦ TrivSqZeroExt.ext (by
      change α (fun i ↦ (Function.update u r (c • v) i).fst) =
        c • α (fun i ↦ (Function.update u r v i).fst)
      rw [fst_update_triv, fst_update_triv, TrivSqZeroExt.fst_smul,
        ← HochschildCochain.coe_toMultilinearMap, MultilinearMap.map_update_smul,
          RingHom.id_apply])
      (cochainSectionDual_update_smul α u r c v))⟩

variable (R Λ) in
/-- Explicit `R`-linear section `HochschildCochain R Λ n →ₗ[R] HochschildCochain R
(TrivialExtension R Λ) n` of `HochschildCochain.retractMap (fstHom R Λ) (inlAlgHom R Λ) n`. -/
def cochainSection (n : ℕ) :
    HochschildCochain R Λ n →ₗ[R] HochschildCochain R (TrivialExtension R Λ) n :=
  match n with
  | 0 => { toFun := fun α ↦ HochschildCochain.constOfIsEmpty R (TrivialExtension R Λ)
             (TrivSqZeroExt.inl (α 0))
           map_add' := fun α β ↦ by ext u <;> simp
           map_smul' := fun r α ↦ by ext u <;> simp }
  | m + 1 =>
    { toFun := cochainSectionSucc m
      map_add' := fun α β ↦ by
        ext u; · rfl
        · change (cochainSectionDual (α + β) u) _ = (cochainSectionDual α u +
            cochainSectionDual β u) _
          simp only [cochainSectionDual, TrivialExtensionDual.add_apply,
            TrivialExtensionDual.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            HochschildCochain.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r α ↦ by
        ext u; · rfl
        · change (cochainSectionDual (r • α) u) _ = (r • cochainSectionDual α u) _
          rw [TrivialExtensionDual.scalar_smul_apply]
          simp only [cochainSectionDual, TrivialExtensionDual.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, HochschildCochain.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← smul_eq_mul r _, smul_comm, smul_eq_mul] }

@[simp] theorem cochainSection_zero (α : HochschildCochain R Λ 0) : cochainSection R Λ 0 α =
    HochschildCochain.constOfIsEmpty R (TrivialExtension R Λ) (TrivSqZeroExt.inl (α 0)) := by rfl

@[simp] theorem cochainSection_succ_fst {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (u : Fin (m + 1) → TrivialExtension R Λ) :
    (cochainSection R Λ (m + 1) α u).fst = α fun i ↦ (u i).fst := by rfl

@[simp] theorem cochainSection_succ_snd {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (u : Fin (m + 1) → TrivialExtension R Λ) (x : Λ) : (cochainSection R Λ (m + 1) α u).snd x =
      ∑ k : Fin (m + 1), ((-1 : ℤ) ^ ((m + 1) * ((k : ℕ) + 1))) •
        (u k).snd (α (rotInsert k x fun i ↦ (u i).fst)) := by rfl

@[simp] theorem cochainSection_inl (n : ℕ) (α : HochschildCochain R Λ n) (a : Fin n → Λ) :
    cochainSection R Λ n α (fun i ↦ TrivSqZeroExt.inl (a i)) = TrivSqZeroExt.inl (α a) := by
  cases n with
  | zero => rw [cochainSection_zero, HochschildCochain.constOfIsEmpty_apply]
            exact congrArg (fun u ↦ TrivSqZeroExt.inl (α u)) (Subsingleton.elim 0 a)
  | succ m => apply TrivSqZeroExt.ext <;> [simp; (ext x; simp)]

/-- `cochainSection` is a right inverse to `HochschildCochain.retractMap (fstHom R Λ)
(inlAlgHom R Λ) n`. -/
theorem retractMap_cochainSection (n : ℕ) (α : HochschildCochain R Λ n) :
    HochschildCochain.retractMap (fstHom R Λ) (inlAlgHom R Λ) n (cochainSection R Λ n α) = α := by
  ext a; simp

end SectionMap

section CoboundarySection

variable {R Λ : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]

private lemma negOnePow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have ha : (-1 : ℤ) ^ (a + b) = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ a = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : ℤ) ^ b := by rw [ha, one_mul]

private lemma negOnePow_eq_of_add_mod {p a b : ℕ} (h : (a + b) % 2 = 0) :
    (-1 : ℤ) ^ (p + a) = (-1 : ℤ) ^ (p + b) :=
  negOnePow_eq_of_even_add ⟨p + (a + b) / 2, by omega⟩

private lemma negOnePow_mid_eq {m k a b : ℕ} (h : (a + m + b) % 2 = 0) :
    (-1 : ℤ) ^ (m * k + a) = (-1 : ℤ) ^ ((m + 2) * (k + 1) + b) := by
  rw [show (m + 2) * (k + 1) + b = m * k + (m + 2 * k + 2 + b) by ring]
  exact negOnePow_eq_of_add_mod (by omega)

private def replacePrefix {N : ℕ} (q : ℕ) (w : Fin N → TrivialExtension R Λ) (k : Fin N) :
    Fin N → TrivialExtension R Λ :=
  fun i ↦ if (i : ℕ) < q ∧ i ≠ k then TrivSqZeroExt.inl (w i).fst else w i

private lemma apply_replacePrefix_eq {M : Type*} [AddCommGroup M] [Module R M] {N : ℕ}
    (F : (Fin N → TrivialExtension R Λ) →ₘₗ[R] M)
    (htwo : ∀ u : Fin N → TrivialExtension R Λ,
      (∃ i j : Fin N, i ≠ j ∧ (u i).fst = 0 ∧ (u j).fst = 0) → F u = 0)
    (w : Fin N → TrivialExtension R Λ) (k : Fin N) (hk : (w k).fst = 0)
    (q : ℕ) (hq : q ≤ N) : F (replacePrefix q w k) = F w := by
  induction q with
  | zero => have h0 : replacePrefix 0 w k = w := by funext i; simp [replacePrefix]
            rw [h0]
  | succ q ih =>
    have hqn : q < N := by omega
    let r : Fin N := ⟨q, hqn⟩; have hrval : (r : ℕ) = q := rfl; have ihq := ih (Nat.le_of_lt hqn)
    by_cases hrk : r = k
    · have hrep : replacePrefix (q + 1) w k = replacePrefix q w k := by
        funext i; simp only [replacePrefix]; by_cases h₂ : (i : ℕ) < q ∧ i ≠ k
        · have h₁ : (i : ℕ) < q + 1 ∧ i ≠ k := ⟨by omega, h₂.2⟩; simp only [h₁, h₂]
        · have h₁ : ¬((i : ℕ) < q + 1 ∧ i ≠ k) := fun ⟨hlt, hne⟩ ↦
            h₂ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun hq ↦ hne (hrk ▸ Fin.ext hq), hne⟩
          simp only [h₁, h₂]
      rw [hrep, ihq]
    · have hsplit : replacePrefix q w k = Function.update (replacePrefix (q + 1) w k) r
          (TrivSqZeroExt.inl (w r).fst + TrivSqZeroExt.inr (w r).snd) := by
        funext i; by_cases hir : i = r
        · subst hir; simp only [replacePrefix, Function.update_self,
            TrivSqZeroExt.inl_fst_add_inr_snd_eq]; split_ifs with h1 <;> [omega; rfl]
        · rw [Function.update_of_ne hir]; have hival : (i : ℕ) ≠ q := fun h ↦ hir (Fin.ext h)
          simp only [replacePrefix]; split_ifs <;> first | rfl | omega
      have hfst : Function.update (replacePrefix (q + 1) w k) r (TrivSqZeroExt.inl (w r).fst) =
          replacePrefix (q + 1) w k := by
        funext i; by_cases hir : i = r
        · subst hir; simp only [replacePrefix, Function.update_self]
          split_ifs with h1 <;> [rfl; exact absurd ⟨by omega, hrk⟩ h1]
        · rw [Function.update_of_ne hir]
      have hzero : F (Function.update (replacePrefix (q + 1) w k) r
          (TrivSqZeroExt.inr (w r).snd)) = 0 := by
        apply htwo; refine ⟨r, k, hrk, by simp, ?_⟩
        rw [Function.update_of_ne (Ne.symm hrk)]; simpa [replacePrefix] using hk
      rw [← ihq, hsplit, F.map_update_add, hfst, hzero, add_zero]

private def prefixInl {N : ℕ} (q : ℕ) (u : Fin N → TrivialExtension R Λ) :
    Fin N → TrivialExtension R Λ := fun i ↦ if (i : ℕ) < q then TrivSqZeroExt.inl (u i).fst else u i

private lemma multilinearMap_ext_trivSqZeroExt {M : Type*} [AddCommGroup M] [Module R M] {N : ℕ}
    {F G : (Fin N → TrivialExtension R Λ) →ₘₗ[R] M}
    (hinl : ∀ a : Fin N → Λ,
      F (fun i ↦ TrivSqZeroExt.inl (a i)) = G fun i ↦ TrivSqZeroExt.inl (a i))
    (hsingle : ∀ (a : Fin N → Λ) (k : Fin N) (f : TrivialExtensionDual R Λ),
      F (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f)) =
        G (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f)))
    (htwo : ∀ u : Fin N → TrivialExtension R Λ,
      (∃ i j : Fin N, i ≠ j ∧ (u i).fst = 0 ∧ (u j).fst = 0) → F u = 0 ∧ G u = 0) : F = G := by
  ext u
  have hprefix : ∀ d : ℕ, d ≤ N → F (prefixInl (N - d) u) = G (prefixInl (N - d) u) := by
    intro d; induction d with
    | zero => intro _; have hN : prefixInl (N - 0) u = fun i ↦ TrivSqZeroExt.inl (u i).fst := by
                funext i; simp [prefixInl, i.isLt]
              rw [hN]; exact hinl _
    | succ d ih =>
      intro hd; let q := N - (d + 1); have hqN : q < N := by omega
      have ihq : F (prefixInl (q + 1) u) = G (prefixInl (q + 1) u) :=
        (by omega : q + 1 = N - d) ▸ ih (Nat.le_of_lt hd)
      let r : Fin N := ⟨q, hqN⟩
      have hsplit : prefixInl q u = Function.update (prefixInl (q + 1) u) r
          (TrivSqZeroExt.inl (u r).fst + TrivSqZeroExt.inr (u r).snd) := by
        funext i; by_cases hir : i = r
        · subst hir
          simp only [prefixInl, Function.update_self, TrivSqZeroExt.inl_fst_add_inr_snd_eq]
          split_ifs with h1 <;> [exact absurd h1 (by simp [r]); rfl]
        · rw [Function.update_of_ne hir]; have hival : (i : ℕ) ≠ q := fun h ↦ hir (Fin.ext h)
          simp only [prefixInl]; split_ifs <;> first | rfl | omega
      have hfst : Function.update (prefixInl (q + 1) u) r (TrivSqZeroExt.inl (u r).fst) =
          prefixInl (q + 1) u := by
        funext i; by_cases hir : i = r
        · subst hir; simp only [prefixInl, Function.update_self]
          split_ifs with h1 <;> [rfl; exact absurd (by simp [r]) h1]
        · rw [Function.update_of_ne hir]
      let w := Function.update (prefixInl (q + 1) u) r (TrivSqZeroExt.inr (u r).snd)
      have hrepF := apply_replacePrefix_eq F (fun v hv ↦ (htwo v hv).1) w r (by simp [w]) N le_rfl
      have hrepG := apply_replacePrefix_eq G (fun v hv ↦ (htwo v hv).2) w r (by simp [w]) N le_rfl
      have hrep_eq : replacePrefix N w r = Function.update (fun i ↦ TrivSqZeroExt.inl (u i).fst) r
          (TrivSqZeroExt.inr (u r).snd) := by
        funext i; by_cases hir : i = r
        · subst hir; simp [replacePrefix, w]
        · have hmem : (i : ℕ) < N ∧ i ≠ r := ⟨i.isLt, hir⟩
          have hrep1 : replacePrefix N w r i = TrivSqZeroExt.inl (w i).fst := by
            simp [replacePrefix, hmem]
          rw [hrep1, Function.update_of_ne hir]; dsimp only [w]; rw [Function.update_of_ne hir]
          by_cases hiq : (i : ℕ) < q + 1 <;> simp [prefixInl, hiq]
      have hsingle_w : F w = G w := by rw [← hrepF, ← hrepG, hrep_eq]; exact hsingle _ r (u r).snd
      rw [show N - (d + 1) = q from rfl, hsplit, F.map_update_add, G.map_update_add, hfst, ihq]
      exact congrArg (_ + ·) hsingle_w
  have h0 := hprefix N le_rfl; have hpre0 : prefixInl (N - N) u = u := by funext i; simp [prefixInl]
  rwa [hpre0] at h0

private lemma cochainSection_succ_fst_eq_zero_of_fst_zero {m : ℕ}
    (β : HochschildCochain R Λ (m + 1)) (u : Fin (m + 1) → TrivialExtension R Λ)
    (hi : ∃ i : Fin (m + 1), (u i).fst = 0) : (cochainSection R Λ (m + 1) β u).fst = 0 := by
  obtain ⟨i, hi⟩ := hi; rw [cochainSection_succ_fst]
  exact β.toMultilinearMap.map_coord_zero i hi

private lemma cochainSection_succ_eq_zero_of_two_fst_zero {m : ℕ}
    (β : HochschildCochain R Λ (m + 1)) (u : Fin (m + 1) → TrivialExtension R Λ)
    (hi : ∃ i j : Fin (m + 1), i ≠ j ∧ (u i).fst = 0 ∧ (u j).fst = 0) :
    cochainSection R Λ (m + 1) β u = 0 := by
  obtain ⟨i, j, hij, hi0, hj0⟩ := hi; apply TrivSqZeroExt.ext
  · exact cochainSection_succ_fst_eq_zero_of_fst_zero β u ⟨i, hi0⟩
  · ext x; rw [cochainSection_succ_snd, TrivSqZeroExt.snd_zero, TrivialExtensionDual.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    obtain ⟨r, hrk, hr0⟩ : ∃ r : Fin (m + 1), r ≠ k ∧ (u r).fst = 0 := by
      by_cases hki : i = k <;> [exact ⟨j, hki ▸ hij.symm, hj0⟩; exact ⟨i, hki, hi0⟩]
    have harg0 : rotInsert k x (fun p ↦ (u p).fst) (rotIdx k r hrk) = 0 := by
      rw [rotInsert_rotIdx k r hrk, hr0]
    rw [← HochschildCochain.coe_toMultilinearMap,
      β.toMultilinearMap.map_coord_zero (rotIdx k r hrk) harg0, map_zero, smul_zero]

private lemma coboundary_cochainSection_eq_zero_of_two_fst_zero {m : ℕ}
    (α : HochschildCochain R Λ (m + 1)) (u : Fin (m + 2) → TrivialExtension R Λ)
    (hi : ∃ i j : Fin (m + 2), i ≠ j ∧ (u i).fst = 0 ∧ (u j).fst = 0) :
    hochschildCoboundaryDeg R (TrivialExtension R Λ) (m + 1) (cochainSection R Λ (m + 1) α) u =
      0 := by
  obtain ⟨i, j, hij, hi0, hj0⟩ := hi; rw [hochschildCoboundaryDeg_apply]
  have hfst_mul_zero : ∀ x y : TrivialExtension R Λ, x.fst = 0 → y.fst = 0 → x * y = 0 :=
    fun x y hx hy ↦ by rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x,
      ← TrivSqZeroExt.inl_fst_add_inr_snd_eq y, hx, hy, TrivSqZeroExt.inl_zero, zero_add, zero_add,
      TrivSqZeroExt.inr_mul_inr]
  have hleft : u 0 * cochainSection R Λ (m + 1) α (Fin.tail u) = 0 := by
    by_cases h0 : i = 0 ∨ j = 0
    · have hu0 : (u 0).fst = 0 := by rcases h0 with rfl | rfl <;> assumption
      obtain ⟨⟨r, hr⟩, hr0, hru⟩ : ∃ r : Fin (m + 2), r ≠ 0 ∧ (u r).fst = 0 := by
        rcases h0 with rfl | rfl <;> [exact ⟨j, hij.symm, hj0⟩; exact ⟨i, hij, hi0⟩]
      have hrpos : 0 < r := Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h)
      exact hfst_mul_zero _ _ hu0 <| cochainSection_succ_fst_eq_zero_of_fst_zero α (Fin.tail u)
        ⟨⟨r - 1, by omega⟩, by simpa [Fin.tail_def, Nat.sub_add_cancel hrpos] using hru⟩
    · push Not at h0
      have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ h0.1 (Fin.ext h)
      have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ h0.2 (Fin.ext h)
      rw [cochainSection_succ_eq_zero_of_two_fst_zero α (Fin.tail u)
        ⟨⟨(i : ℕ) - 1, by omega⟩, ⟨(j : ℕ) - 1, by omega⟩, fun h ↦ hij (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)),
          by simpa [Fin.tail_def, Nat.sub_add_cancel hipos] using hi0,
          by simpa [Fin.tail_def, Nat.sub_add_cancel hjpos] using hj0⟩, mul_zero]
  have hright : cochainSection R Λ (m + 1) α (Fin.init u) * u (Fin.last (m + 1)) = 0 := by
    by_cases hlast : i = Fin.last (m + 1) ∨ j = Fin.last (m + 1)
    · have hulast : (u (Fin.last (m + 1))).fst = 0 := by
        rcases hlast with rfl | rfl <;> assumption
      obtain ⟨r, hrn, hru⟩ : ∃ r : Fin (m + 2), r ≠ Fin.last (m + 1) ∧ (u r).fst = 0 := by
        rcases hlast with rfl | rfl <;> [exact ⟨j, hij.symm, hj0⟩; exact ⟨i, hij, hi0⟩]
      have hrlt : (r : ℕ) < m + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) fun h ↦
        hrn (Fin.ext h)
      exact hfst_mul_zero _ _ (cochainSection_succ_fst_eq_zero_of_fst_zero α (Fin.init u)
        ⟨⟨(r : ℕ), hrlt⟩, by simpa [Fin.init_def] using hru⟩) hulast
    · push Not at hlast
      have hilt : (i : ℕ) < m + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦
        hlast.1 (Fin.ext h)
      have hjlt : (j : ℕ) < m + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦
        hlast.2 (Fin.ext h)
      rw [cochainSection_succ_eq_zero_of_two_fst_zero α (Fin.init u)
        ⟨⟨(i : ℕ), hilt⟩, ⟨(j : ℕ), hjlt⟩, fun h ↦ hij (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; exact this)),
          by simpa [Fin.init_def] using hi0, by simpa [Fin.init_def] using hj0⟩, zero_mul]
  have hmid : ∀ r : Fin (m + 1),
      cochainSection R Λ (m + 1) α (Fin.contractNth r.castSucc (· * ·) u) = 0 := by
    intro r; have := r.isLt; have := i.isLt; have := j.isLt
    by_cases hij_adj : ((i : ℕ) = (r : ℕ) ∧ (j : ℕ) = (r : ℕ) + 1) ∨
        ((j : ℕ) = (r : ℕ) ∧ (i : ℕ) = (r : ℕ) + 1)
    · have hmul0 : Fin.contractNth r.castSucc (· * ·) u r = 0 := by
        rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
        rcases hij_adj with ⟨hi_eq, hj_eq⟩ | ⟨hj_eq, hi_eq⟩
        · rw [show r.castSucc = i from Fin.ext (by simp [hi_eq]),
            show r.succ = j from Fin.ext (by simp [hj_eq])]; exact hfst_mul_zero _ _ hi0 hj0
        · rw [show r.castSucc = j from Fin.ext (by simp [hj_eq]),
            show r.succ = i from Fin.ext (by simp [hi_eq])]; exact hfst_mul_zero _ _ hj0 hi0
      exact (cochainSection R Λ (m + 1) α).toMultilinearMap.map_coord_zero r hmul0
    · let mapIdx (p : Fin (m + 2)) : Fin (m + 1) :=
        if h : (p : ℕ) ≤ (r : ℕ) then ⟨(p : ℕ), by omega⟩ else ⟨(p : ℕ) - 1, by omega⟩
      have hmap_fst : ∀ p : Fin (m + 2), (u p).fst = 0 →
          (Fin.contractNth r.castSucc (· * ·) u (mapIdx p)).fst = 0 := by
        intro p hp; have := p.isLt; dsimp only [mapIdx]
        rcases lt_trichotomy (p : ℕ) (r : ℕ) with hpr | hpr | hpr
        · simp only [hpr.le, ↓reduceDIte]
          rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hpr)]
          exact hp
        · simp only [hpr.le, ↓reduceDIte]
          rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp only [Fin.val_castSucc]; exact hpr),
            TrivSqZeroExt.fst_mul, show (⟨(p : ℕ), by omega⟩ : Fin (m + 1)).castSucc = p from
            Fin.ext rfl, hp, zero_mul]
        · have hnot : ¬((p : ℕ) ≤ (r : ℕ)) := by omega
          simp only [hnot, ↓reduceDIte]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpr) with heq | hgt'
          · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp; omega), TrivSqZeroExt.fst_mul,
              show (⟨(p : ℕ) - 1, by omega⟩ : Fin (m + 1)).succ = p from Fin.ext (by simp; omega),
              hp, mul_zero]
          · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega), show (⟨(p : ℕ) - 1,
              by omega⟩ : Fin (m + 1)).succ = p from Fin.ext (by simp; omega)]; exact hp
      have hne : mapIdx i ≠ mapIdx j := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only [mapIdx] at hv
        by_cases hi_le : (i : ℕ) ≤ (r : ℕ) <;> by_cases hj_le : (j : ℕ) ≤ (r : ℕ)
        · simp only [hi_le, hj_le, ↓reduceDIte] at hv; exact hij (Fin.ext hv)
        · simp only [hi_le, hj_le, ↓reduceDIte] at hv; exact hij_adj (Or.inl ⟨by omega, by omega⟩)
        · simp only [hi_le, hj_le, ↓reduceDIte] at hv; exact hij_adj (Or.inr ⟨by omega, by omega⟩)
        · simp only [hi_le, hj_le, ↓reduceDIte] at hv; exact hij (Fin.ext (by omega))
      exact cochainSection_succ_eq_zero_of_two_fst_zero α _
        ⟨mapIdx i, mapIdx j, hne, hmap_fst i hi0, hmap_fst j hj0⟩
  rw [hleft, smul_zero, zero_add, hright, add_zero]
  refine Finset.sum_eq_zero fun r _ ↦ by rw [hmid r, smul_zero]

private lemma coboundary_cochainSection_inl {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) : hochschildCoboundaryDeg R (TrivialExtension R Λ) (m + 1)
      (cochainSection R Λ (m + 1) α) (fun i ↦ TrivSqZeroExt.inl (a i)) = cochainSection R Λ (m + 2)
      (hochschildCoboundaryDeg R Λ (m + 1) α) (fun i ↦ TrivSqZeroExt.inl (a i)) := by
  rw [cochainSection_inl, hochschildCoboundaryDeg_apply, hochschildCoboundaryDeg_apply]
  have htail : Fin.tail (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) =
      fun i ↦ TrivSqZeroExt.inl (Fin.tail a i) := rfl
  have hinit : Fin.init (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) =
      fun i ↦ TrivSqZeroExt.inl (Fin.init a i) := rfl
  have hcontract (j : Fin (m + 1)) : Fin.contractNth j.castSucc (· * ·) (fun i ↦
      (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) = fun i ↦ TrivSqZeroExt.inl
      (Fin.contractNth j.castSucc (· * ·) a i) :=
    (Fin.comp_contractNth (· * ·) (· * ·) (map_mul (inlAlgHom R Λ)) j.castSucc a).symm
  simp_rw [htail, hinit, hcontract, cochainSection_inl]; change _ = inlAlgHom R Λ _
  simp only [map_add, map_zsmul, map_mul, map_sum, inlAlgHom_apply]

private lemma coboundary_cochainSection_fst {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (u : Fin (m + 2) → TrivialExtension R Λ) : (hochschildCoboundaryDeg R (TrivialExtension R Λ)
      (m + 1) (cochainSection R Λ (m + 1) α) u).fst =
      hochschildCoboundaryDeg R Λ (m + 1) α fun i ↦ (u i).fst := by
  rw [← fstHom_apply, hochschildCoboundaryDeg_apply, hochschildCoboundaryDeg_apply, map_add,
    map_add, map_zsmul, map_mul, map_sum, map_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)) rfl
  rw [map_zsmul, fstHom_apply, cochainSection_succ_fst]
  have hcomp : (fun i ↦ (Fin.contractNth j.castSucc (· * ·) u i).fst) =
      Fin.contractNth j.castSucc (· * ·) fun i ↦ (u i).fst := by
    simpa [Function.comp_def, fstHom_apply] using
      Fin.comp_contractNth (· * ·) (· * ·) (map_mul (fstHom R Λ)) j.castSucc u
  exact congrArg (_ • α ·) hcomp

private lemma cochainSection_succ_snd_update_inr {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (b : Fin (m + 1) → Λ) (p : Fin (m + 1)) (g : TrivialExtensionDual R Λ) (y : Λ) :
    (cochainSection R Λ (m + 1) α (Function.update (fun i ↦ TrivSqZeroExt.inl (b i)) p
      (TrivSqZeroExt.inr g))).snd y = ((-1 : ℤ) ^ ((m + 1) * ((p : ℕ) + 1))) •
      g (α (rotInsert p y b)) := by
  rw [cochainSection_succ_snd, Finset.sum_eq_single p]
  · simp only [Function.update_self, TrivSqZeroExt.snd_inr]; congr 3
    have hfst : (fun i ↦ (Function.update (fun i ↦ (TrivSqZeroExt.inl (b i) :
        TrivialExtension R Λ)) p (TrivSqZeroExt.inr g) i).fst) = Function.update b p 0 := by
      funext i; by_cases hi : i = p <;> simp [hi]
    rw [hfst, rotInsert_update_self]
  · intro q _ hqp; simp [Function.update_of_ne hqp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma contractNth_update_inr_of_ne {m : ℕ} (a : Fin (m + 2) → Λ) (k : Fin (m + 2))
    (f : TrivialExtensionDual R Λ) (j : Fin (m + 1)) (h1 : j.castSucc ≠ k) (h2 : j.succ ≠ k) :
    Fin.contractNth j.castSucc (· * ·) (Function.update
        (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) k (TrivSqZeroExt.inr f)) =
      Function.update (fun i ↦ TrivSqZeroExt.inl (Fin.contractNth j.castSucc (· * ·) a i))
        (if h : (k : ℕ) < (j : ℕ) then ⟨(k : ℕ), by omega⟩ else ⟨(k : ℕ) - 1, by
          have := k.isLt; have := j.isLt; have : (j : ℕ) ≠ (k : ℕ) := fun h ↦ h1 (Fin.ext h)
          have : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ h2 (Fin.ext h); omega⟩)
        (TrivSqZeroExt.inr f) := by
  have : (j : ℕ) ≠ (k : ℕ) := fun h ↦ h1 (Fin.ext h)
  have : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ h2 (Fin.ext h); funext r
  let p : Fin (m + 1) := if h : (k : ℕ) < (j : ℕ) then ⟨(k : ℕ), by omega⟩
    else ⟨(k : ℕ) - 1, by have := k.isLt; have := j.isLt; omega⟩
  rcases lt_trichotomy r j with hrj | rfl | hrj
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hrj]; by_cases hrk : (r : ℕ) = (k : ℕ)
    · have hklt : (k : ℕ) < (j : ℕ) := by have := Fin.lt_def.mp hrj; omega
      rw [show r = p from Fin.ext (by dsimp [p]; simp [hklt, hrk]), Function.update_self,
        show p.castSucc = k from Fin.ext (by dsimp [p]; simp [hklt]), Function.update_self]
    · have hne : r ≠ p := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [p] at hv; have := Fin.lt_def.mp hrj
        split_ifs at hv <;> dsimp at hv <;> omega
      rw [Function.update_of_ne hne, Function.update_of_ne (fun h ↦ hrk (by
        simpa using congrArg Fin.val h)), Fin.contractNth_apply_of_lt _ _ _ _ hrj]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    have hne : r ≠ p := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [p] at hv; split_ifs at hv <;> dsimp at hv <;> omega
    rw [Function.update_of_ne hne, Function.update_of_ne h1, Function.update_of_ne h2,
      Fin.contractNth_apply_of_eq _ _ _ _ rfl, TrivSqZeroExt.inl_mul]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hrj]; by_cases hrk : (r : ℕ) + 1 = (k : ℕ)
    · have hkgt : ¬((k : ℕ) < (j : ℕ)) := by have := Fin.lt_def.mp hrj; omega
      rw [show r = p from Fin.ext (by dsimp [p]; simp [hkgt]; omega), Function.update_self,
        show p.succ = k from Fin.ext (by dsimp [p]; simp [hkgt]; omega), Function.update_self]
    · have hne : r ≠ p := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [p] at hv; have := Fin.lt_def.mp hrj
        split_ifs at hv <;> dsimp at hv <;> omega
      rw [Function.update_of_ne hne, Function.update_of_ne (fun h ↦ hrk (by
        simpa using congrArg Fin.val h)), Fin.contractNth_apply_of_gt _ _ _ _ hrj]

private lemma contractNth_update_inr_castSucc {m : ℕ} (a : Fin (m + 2) → Λ) (j : Fin (m + 1))
    (f : TrivialExtensionDual R Λ) : Fin.contractNth j.castSucc (· * ·) (Function.update
      (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) j.castSucc
      (TrivSqZeroExt.inr f)) = Function.update (fun i ↦ TrivSqZeroExt.inl
        (Fin.contractNth j.castSucc (· * ·) a i)) j
      (TrivSqZeroExt.inr (MulOpposite.op (a j.succ) • f)) := by
  funext r; rcases lt_trichotomy r j with hrj | rfl | hrj
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hrj, Function.update_of_ne hrj.ne,
      Function.update_of_ne (Fin.castSucc_lt_castSucc_iff.mpr hrj).ne,
      Fin.contractNth_apply_of_lt _ _ _ _ hrj]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Function.update_self, Function.update_self,
      Function.update_of_ne (Fin.castSucc_lt_succ).ne', TrivSqZeroExt.inr_mul_inl]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hrj, Function.update_of_ne hrj.ne',
      Function.update_of_ne (fun h ↦ by
        have hv := congrArg Fin.val h; have := Fin.lt_def.mp hrj; simp at hv; omega),
      Fin.contractNth_apply_of_gt _ _ _ _ hrj]

private lemma contractNth_update_inr_succ {m : ℕ} (a : Fin (m + 2) → Λ) (j : Fin (m + 1))
    (f : TrivialExtensionDual R Λ) : Fin.contractNth j.castSucc (· * ·) (Function.update
      (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) j.succ (TrivSqZeroExt.inr f)) =
      Function.update (fun i ↦ TrivSqZeroExt.inl (Fin.contractNth j.castSucc (· * ·) a i)) j
        (TrivSqZeroExt.inr (a j.castSucc • f)) := by
  funext r; rcases lt_trichotomy r j with hrj | rfl | hrj
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hrj, Function.update_of_ne hrj.ne,
      Function.update_of_ne (fun h ↦ by
        have hv := congrArg Fin.val h; have := Fin.lt_def.mp hrj; simp at hv; omega),
      Fin.contractNth_apply_of_lt _ _ _ _ hrj]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Function.update_self, Function.update_self,
      Function.update_of_ne (Fin.castSucc_lt_succ).ne, TrivSqZeroExt.inl_mul_inr]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hrj, Function.update_of_ne hrj.ne',
      Function.update_of_ne (Fin.succ_lt_succ_iff.mpr hrj).ne',
      Fin.contractNth_apply_of_gt _ _ _ _ hrj]

private lemma sum_fin_split4 {M : Type*} [AddCommMonoid M] {N p q : ℕ}
    (h : p + 1 + 1 + q = N) (g : Fin N → M) :
    ∑ j : Fin N, g j = (∑ i : Fin p, g ⟨i, by omega⟩) + g ⟨p, by omega⟩ + g ⟨p + 1, by omega⟩ +
      (∑ i : Fin q, g ⟨i + p + 2, by omega⟩) := by
  rw [← Fintype.sum_equiv (finCongr h) (fun i ↦ g (finCongr h i)) g (fun _ ↦ rfl)]
  simp only [Fin.sum_univ_add, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ congrArg g (Fin.ext (by simp)))
    (congrArg g (Fin.ext (by simp)))) (congrArg g (Fin.ext (by simp))))
    (Finset.sum_congr rfl fun i _ ↦ congrArg g (Fin.ext (by simp; omega)))

private lemma coboundary_single_left_of_pos {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) {k : Fin (m + 2)} (hk1 : 0 < (k : ℕ)) (f : TrivialExtensionDual R Λ)
    (x : Λ) : (Function.update (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) k
      (TrivSqZeroExt.inr f) 0 * cochainSection R Λ (m + 1) α (Fin.tail (Function.update
        (fun i ↦ TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f)))).snd x =
      (-1 : ℤ) ^ ((m + 1) * (k : ℕ)) • f (α (Fin.contractNth
        (⟨m + 1 - (k : ℕ), by omega⟩ : Fin (m + 1)).castSucc (· * ·) (rotInsert k x a))) := by
  let kpred : Fin (m + 1) := ⟨(k : ℕ) - 1, by omega⟩
  have hu0 : Function.update (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ))
      k (TrivSqZeroExt.inr f) 0 = TrivSqZeroExt.inl (a 0) :=
    Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) _ _
  have htail : Fin.tail (Function.update (fun i ↦ (TrivSqZeroExt.inl (a i) :
      TrivialExtension R Λ)) k (TrivSqZeroExt.inr f)) =
      Function.update (fun i ↦ TrivSqZeroExt.inl (Fin.tail a i)) kpred (TrivSqZeroExt.inr f) := by
    funext i; by_cases hi : i = kpred
    · subst hi; simp [Fin.tail_def, show kpred.succ = k from Fin.ext (by simp [kpred]; omega)]
    · rw [Function.update_of_ne hi]; exact Function.update_of_ne (fun h ↦ hi (Fin.ext (by
        have := congrArg Fin.val h; simp [kpred] at *; omega))) _ _
  rw [hu0, TrivSqZeroExt.inl_mul_eq_smul, TrivSqZeroExt.snd_smul, TrivialExtensionDual.smul_apply,
    htail, cochainSection_succ_snd_update_inr]
  simp only [kpred, Nat.sub_add_cancel hk1]; congr 3; exact rotInsert_contract_left hk1 x a

private lemma coboundary_single_right_of_lt {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) {k : Fin (m + 2)} (hk2 : (k : ℕ) < m + 1) (f : TrivialExtensionDual R Λ)
    (x : Λ) : (cochainSection R Λ (m + 1) α (Fin.init (Function.update (fun i ↦
      TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f))) * Function.update (fun i ↦
      (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) k (TrivSqZeroExt.inr f)
      (Fin.last (m + 1))).snd x = (-1 : ℤ) ^ ((m + 1) * ((k : ℕ) + 1)) • f (α (Fin.contractNth
      (⟨m - (k : ℕ), by omega⟩ : Fin (m + 1)).castSucc (· * ·) (rotInsert k x a))) := by
  let kcur : Fin (m + 1) := ⟨(k : ℕ), hk2⟩
  have hulast : Function.update (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ))
      k (TrivSqZeroExt.inr f) (Fin.last (m + 1)) = TrivSqZeroExt.inl (a (Fin.last (m + 1))) :=
    Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) _ _
  have hinit : Fin.init (Function.update (fun i ↦ (TrivSqZeroExt.inl (a i) :
      TrivialExtension R Λ)) k (TrivSqZeroExt.inr f)) =
      Function.update (fun i ↦ TrivSqZeroExt.inl (Fin.init a i)) kcur (TrivSqZeroExt.inr f) := by
    funext i; by_cases hi : i = kcur
    · subst hi; simp [Fin.init_def, show kcur.castSucc = k from Fin.ext (by simp [kcur])]
    · rw [Function.update_of_ne hi]; refine Function.update_of_ne (fun h ↦ hi (Fin.ext ?_)) _ _
      have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this
  rw [hulast, TrivSqZeroExt.mul_inl_eq_op_smul, TrivSqZeroExt.snd_smul,
    TrivialExtensionDual.op_smul_apply, MulOpposite.unop_op, hinit,
    cochainSection_succ_snd_update_inr]
  simp only [kcur]; congr 3; exact rotInsert_contract_right hk2 x a

private lemma coboundary_single_mid_lt {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) {k : Fin (m + 2)} {j : Fin (m + 1)} (hjk : (j : ℕ) + 1 < (k : ℕ))
    (f : TrivialExtensionDual R Λ) (x : Λ) : (cochainSection R Λ (m + 1) α (Fin.contractNth
      j.castSucc (· * ·) (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k
        (TrivSqZeroExt.inr f)))).snd x = (-1 : ℤ) ^ ((m + 1) * (k : ℕ)) • f (α (Fin.contractNth
      (⟨(j : ℕ) + (m + 2 - (k : ℕ)), by omega⟩ : Fin (m + 1)).castSucc (· * ·)
      (rotInsert k x a))) := by
  have hne1 : j.castSucc ≠ k := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hne2 : j.succ ≠ k := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hc := contractNth_update_inr_of_ne a k f j hne1 hne2
  have hnot : ¬((k : ℕ) < (j : ℕ)) := by omega
  simp only [hnot, ↓reduceDIte] at hc; rw [hc, cochainSection_succ_snd_update_inr]
  simp only [Nat.sub_add_cancel (by omega : 0 < (k : ℕ))]; congr 3
  exact rotInsert_contract_of_lt hjk x a

private lemma coboundary_single_mid_gt {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) {k : Fin (m + 2)} {j : Fin (m + 1)} (hkj : (k : ℕ) < (j : ℕ))
    (f : TrivialExtensionDual R Λ) (x : Λ) : (cochainSection R Λ (m + 1) α (Fin.contractNth
      j.castSucc (· * ·) (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k
        (TrivSqZeroExt.inr f)))).snd x = (-1 : ℤ) ^ ((m + 1) * ((k : ℕ) + 1)) • f (α
      (Fin.contractNth (⟨(j : ℕ) - ((k : ℕ) + 1), by omega⟩ : Fin (m + 1)).castSucc (· * ·)
        (rotInsert k x a))) := by
  have hne1 : j.castSucc ≠ k := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hne2 : j.succ ≠ k := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hc := contractNth_update_inr_of_ne a k f j hne1 hne2
  simp only [hkj, ↓reduceDIte] at hc; rw [hc, cochainSection_succ_snd_update_inr]; congr 3
  exact rotInsert_contract_of_gt hkj x a

private lemma coboundary_single_mid_pred {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) {k : Fin (m + 2)} (hk1 : 0 < (k : ℕ)) (f : TrivialExtensionDual R Λ)
    (x : Λ) : (cochainSection R Λ (m + 1) α (Fin.contractNth (⟨(k : ℕ) - 1, by omega⟩ :
      Fin (m + 1)).castSucc (· * ·) (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k
        (TrivSqZeroExt.inr f)))).snd x = (-1 : ℤ) ^ ((m + 1) * (k : ℕ)) •
      f (α (Fin.init (rotInsert k x a)) * a ⟨(k : ℕ) - 1, by omega⟩) := by
  let kpred : Fin (m + 1) := ⟨(k : ℕ) - 1, by omega⟩
  have hkeq : kpred.succ = k := Fin.ext (by simp [kpred]; omega)
  have hc : Fin.contractNth kpred.castSucc (· * ·) (Function.update (fun i ↦
      (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) k (TrivSqZeroExt.inr f)) = Function.update
      (fun i ↦ TrivSqZeroExt.inl (Fin.contractNth kpred.castSucc (· * ·) a i)) kpred
      (TrivSqZeroExt.inr (a kpred.castSucc • f)) := by
    conv_lhs => rw [← hkeq]; exact contractNth_update_inr_succ a kpred f
  rw [show (⟨(k : ℕ) - 1, by omega⟩ : Fin (m + 1)) = kpred from rfl, hc,
    cochainSection_succ_snd_update_inr]
  simp only [kpred, Nat.sub_add_cancel hk1, TrivialExtensionDual.smul_apply]; congr 2
  have hagree := rotInsert_init_of_agree hk1 x a (Fin.contractNth kpred.castSucc (· * ·) a)
    (fun i hi ↦ Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hi))
    (fun i hi ↦ Fin.contractNth_apply_of_gt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hi))
  rw [hagree, show kpred.castSucc = ⟨(k : ℕ) - 1, by omega⟩ from Fin.ext rfl]

private lemma coboundary_single_mid_cur {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) {k : Fin (m + 2)} (hk2 : (k : ℕ) < m + 1) (f : TrivialExtensionDual R Λ)
    (x : Λ) : (cochainSection R Λ (m + 1) α (Fin.contractNth (⟨(k : ℕ), hk2⟩ :
      Fin (m + 1)).castSucc (· * ·) (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k
        (TrivSqZeroExt.inr f)))).snd x = (-1 : ℤ) ^ ((m + 1) * ((k : ℕ) + 1)) •
      f (a ⟨(k : ℕ) + 1, by omega⟩ * α (Fin.tail (rotInsert k x a))) := by
  let kcur : Fin (m + 1) := ⟨(k : ℕ), hk2⟩; have hkeq : kcur.castSucc = k := Fin.ext rfl
  have hc : Fin.contractNth kcur.castSucc (· * ·) (Function.update (fun i ↦
      (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) k (TrivSqZeroExt.inr f)) = Function.update
      (fun i ↦ TrivSqZeroExt.inl (Fin.contractNth kcur.castSucc (· * ·) a i)) kcur
      (TrivSqZeroExt.inr (MulOpposite.op (a kcur.succ) • f)) := by
    conv_lhs => rw [← hkeq]; exact contractNth_update_inr_castSucc a kcur f
  rw [show (⟨(k : ℕ), hk2⟩ : Fin (m + 1)) = kcur from rfl, hc, cochainSection_succ_snd_update_inr]
  simp only [kcur, TrivialExtensionDual.op_smul_apply, MulOpposite.unop_op]; congr 2
  have hagree := rotInsert_tail_of_agree hk2 x a (Fin.contractNth kcur.castSucc (· * ·) a)
    (fun i hi ↦ Fin.contractNth_apply_of_lt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hi))
    (fun i hi ↦ Fin.contractNth_apply_of_gt _ _ _ _ (by simp only [Fin.val_castSucc]; exact hi))
  rw [hagree, show kcur.succ = ⟨(k : ℕ) + 1, by omega⟩ from Fin.ext (by simp [kcur])]

private lemma coboundary_cochainSection_single_zero {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) (f : TrivialExtensionDual R Λ) (x : Λ) :
    (hochschildCoboundaryDeg R (TrivialExtension R Λ) (m + 1) (cochainSection R Λ (m + 1) α)
        (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) 0 (TrivSqZeroExt.inr f))).snd x =
      (cochainSection R Λ (m + 2) (hochschildCoboundaryDeg R Λ (m + 1) α)
        (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) 0 (TrivSqZeroExt.inr f))).snd x := by
  let u := Function.update (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) 0
    (TrivSqZeroExt.inr f)
  have ht1 : (u 0 * cochainSection R Λ (m + 1) α (Fin.tail u)).snd x = f (α (Fin.tail a) * x) := by
    have htail : Fin.tail u = fun i ↦ TrivSqZeroExt.inl (Fin.tail a i) := by
      funext i; simp [u, Fin.tail_def]
    rw [htail, cochainSection_inl]; simp [u, TrivSqZeroExt.inr_mul_inl]
  have ht2 := coboundary_single_mid_cur α a (k := 0) (Nat.zero_lt_succ m) f x
  rw [show a ⟨((0 : Fin (m + 2)) : ℕ) + 1, _⟩ = a 1 from congrArg a (Fin.ext rfl)] at ht2
  have ht3 (j : Fin m) := coboundary_single_mid_gt α a (k := 0) (j := j.succ) (by simp) f x
  have ht4 := coboundary_single_right_of_lt α a (k := 0) (Nat.zero_lt_succ m) f x
  have hrhs := cochainSection_succ_snd_update_inr (hochschildCoboundaryDeg R Λ (m + 1) α) a 0 f x
  rw [hrhs, hochschildCoboundaryDeg_apply (a := rotInsert (0 : Fin (m + 2)) x a),
    Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, zero_add, mul_one, map_add, map_zsmul, map_sum, smul_add,
    Finset.smul_sum, smul_smul, ← pow_add]; rw [hochschildCoboundaryDeg_apply]
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_sum,
    TrivialExtensionDual.add_apply, TrivialExtensionDual.zsmul_apply,
    TrivialExtensionDual.sum_apply, Fin.sum_univ_succ]
  rw [ht1, show (0 : Fin (m + 1)).castSucc = (⟨((0 : Fin (m + 2)) : ℕ), Nat.zero_lt_succ m⟩ :
    Fin (m + 1)).castSucc from rfl, ht2, ht4]
  have hsum_mid : (∑ j : Fin m, (-1 : ℤ) ^ (m + 1 - (j.succ : ℕ)) • (cochainSection R Λ (m + 1)
      α (Fin.contractNth j.succ.castSucc (· * ·) u)).snd x) = ∑ j : Fin m, (-1 : ℤ) ^ (m + 1 -
      ((j : ℕ) + 1) + (m + 1)) • f (α (j.castSucc.castSucc.contractNth (· * ·)
      (rotInsert (0 : Fin (m + 2)) x a))) := Finset.sum_congr rfl fun j _ ↦ by
    have hk : (⟨(j.succ : ℕ) - ((0 : Fin (m + 2)) + 1), by simp⟩ : Fin (m + 1)) = j.castSucc :=
      Fin.ext (by simp)
    rw [ht3 j, smul_smul, ← pow_add, hk]; simp only [Fin.val_zero, zero_add, mul_one, Fin.val_succ]
  have hinit0 : Fin.init (rotInsert (0 : Fin (m + 2)) x a) = Fin.tail a := by
    funext j; have := j.isLt; simp only [Fin.init_def, Fin.tail_def, rotInsert, Fin.val_castSucc,
      Fin.val_zero, add_zero]; split_ifs <;> first | rfl | omega
  have hrz : rotInsert (0 : Fin (m + 2)) x a 0 = a 1 := by
    rw [rotInsert_zero (Nat.zero_lt_succ m)]; exact congrArg a (Fin.ext rfl)
  have hrl : rotInsert (0 : Fin (m + 2)) x a (Fin.last (m + 1)) = x := by
    convert rotInsert_rotSlot (0 : Fin (m + 2)) x a using 2; exact Fin.ext (by simp)
  rw [hsum_mid, hrz, hinit0, hrl]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_castSucc, Fin.val_last, smul_smul, ← pow_add,
    zero_add, mul_one]
  have hs1 : (-1 : ℤ) ^ (m + 1 + (m + 1)) = (-1 : ℤ) ^ (m + 2 + (m + 2)) :=
    negOnePow_eq_of_even_add ⟨2 * m + 3, by ring⟩
  have hs2 : (-1 : ℤ) ^ (m + 2 + (m + 1 - m)) = (-1 : ℤ) ^ (m + 1) :=
    negOnePow_eq_of_even_add ⟨m + 2, by omega⟩
  have hsum : (∑ j : Fin m, (-1 : ℤ) ^ (m + 1 - (↑j + 1) + (m + 1)) • f (α
      (j.castSucc.castSucc.contractNth (· * ·) (rotInsert (0 : Fin (m + 2)) x a)))) = ∑ j : Fin m,
      (-1 : ℤ) ^ (m + 2 + (m + 1 - ↑j)) • f (α (j.castSucc.castSucc.contractNth (· * ·)
      (rotInsert (0 : Fin (m + 2)) x a))) := Finset.sum_congr rfl fun j _ ↦ by
    congr 1; refine negOnePow_eq_of_even_add ⟨2 * m + 2 - (j : ℕ), by have := j.isLt; omega⟩
  rw [hs1, hs2, hsum]; abel

private lemma coboundary_cochainSection_single_last {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) (f : TrivialExtensionDual R Λ) (x : Λ) :
    (hochschildCoboundaryDeg R (TrivialExtension R Λ) (m + 1) (cochainSection R Λ (m + 1) α)
        (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) (Fin.last (m + 1))
          (TrivSqZeroExt.inr f))).snd x =
      (cochainSection R Λ (m + 2) (hochschildCoboundaryDeg R Λ (m + 1) α)
        (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) (Fin.last (m + 1))
          (TrivSqZeroExt.inr f))).snd x := by
  let kL : Fin (m + 2) := Fin.last (m + 1)
  let u := Function.update (fun i ↦ (TrivSqZeroExt.inl (a i) : TrivialExtension R Λ)) kL
    (TrivSqZeroExt.inr f)
  have hkL : 0 < (kL : ℕ) := by simp [kL]
  have ht1 := coboundary_single_left_of_pos α a hkL f x
  have ht2 (j : Fin m) := coboundary_single_mid_lt α a (k := kL) (j := j.castSucc)
    (by simp [kL, j.isLt]) f x
  have ht3 := coboundary_single_mid_pred α a hkL f x
  rw [show a ⟨(kL : ℕ) - 1, _⟩ = a (Fin.last m).castSucc from
    congrArg a (Fin.ext (by simp [kL]))] at ht3
  have ht4 : (cochainSection R Λ (m + 1) α (Fin.init u) * u (Fin.last (m + 1))).snd x =
      f (x * α (Fin.init a)) := by
    have hinit : Fin.init u = fun i ↦ TrivSqZeroExt.inl (Fin.init a i) := by
      funext i; simp [u, kL, Fin.init_def, (Fin.castSucc_lt_last i).ne]
    rw [hinit, cochainSection_inl]; simp [u, kL, TrivSqZeroExt.inl_mul_inr]
  have hrhs := cochainSection_succ_snd_update_inr (hochschildCoboundaryDeg R Λ (m + 1) α) a kL f x
  rw [hrhs, hochschildCoboundaryDeg_apply (a := rotInsert kL x a), Fin.sum_univ_succ]
  simp only [kL, Fin.val_last, map_add, map_zsmul, map_sum, smul_add, Finset.smul_sum, smul_smul,
    ← pow_add]; rw [hochschildCoboundaryDeg_apply]
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_sum,
    TrivialExtensionDual.add_apply, TrivialExtensionDual.zsmul_apply,
    TrivialExtensionDual.sum_apply, Fin.sum_univ_castSucc]
  rw [ht1, show (Fin.last m).castSucc = (⟨(kL : ℕ) - 1, by simp [kL]⟩ : Fin (m + 1)).castSucc
    from Fin.ext (by simp [kL]), ht3, ht4]
  have hsum_mid : (∑ j : Fin m, (-1 : ℤ) ^ (m + 1 - (j.castSucc : ℕ)) • (cochainSection R Λ
      (m + 1) α (Fin.contractNth j.castSucc.castSucc (· * ·) u)).snd x) = ∑ j : Fin m, (-1 : ℤ) ^
      (m + 1 - (j : ℕ) + (m + 1) * (m + 1)) • f (α (j.succ.castSucc.contractNth (· * ·)
      (rotInsert kL x a))) := Finset.sum_congr rfl fun j _ ↦ by
    have hk1' : (⟨(j.castSucc : ℕ) + (m + 2 - (kL : ℕ)), by simp [kL]⟩ : Fin (m + 1)) = j.succ :=
      Fin.ext (by simp [kL])
    rw [ht2 j, smul_smul, ← pow_add, hk1']; simp [kL]
  have htailL : Fin.tail (rotInsert kL x a) = Fin.init a := by
    funext j; have := j.isLt; simp only [Fin.tail_def, Fin.init_def, rotInsert, kL, Fin.val_succ,
      Fin.val_last]; split_ifs <;> first | (congr 1; exact Fin.ext (by simp; omega)) | omega
  have hrl : rotInsert kL x a (Fin.last (m + 1)) = a (Fin.last m).castSucc := by
    rw [rotInsert_last hkL]; exact congrArg a (Fin.ext (by simp [kL]))
  have hr0 : rotInsert kL x a 0 = x := by
    convert rotInsert_rotSlot kL x a using 2; exact Fin.ext (by simp [kL])
  rw [hsum_mid, hr0, htailL, hrl]
  simp only [kL, Fin.val_last, Fin.val_zero, Nat.sub_zero, Fin.val_succ, smul_smul, ← pow_add,
    show (⟨m + 1 - (m + 1), by omega⟩ : Fin (m + 1)) = 0 from Fin.ext (by simp)]
  have hs0 : (-1 : ℤ) ^ ((m + 2) * (m + 2) + (m + 2)) = 1 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (m + 2); exact Even.neg_one_pow
      ⟨t, by rw [show (m + 2) * (m + 2) + (m + 2) = (m + 2) * (m + 3) by ring, ht]⟩
  have hs1 : (-1 : ℤ) ^ (m + 2 + (m + 1) * (m + 1)) =
      (-1 : ℤ) ^ ((m + 2) * (m + 2) + (m + 1)) :=
    negOnePow_eq_of_even_add ⟨(m + 1) * (m + 1) + 2 * m + 3, by ring⟩
  have hs2 : (-1 : ℤ) ^ (m + 1 - m + (m + 1) * (m + 1)) = (-1 : ℤ) ^ ((m + 2) * (m + 2)) := by
    rw [show m + 1 - m = 1 from by omega]
    exact negOnePow_eq_of_even_add ⟨m * m + 3 * m + 3, by ring⟩
  have hsum : (∑ j : Fin m, (-1 : ℤ) ^ (m + 1 - ↑j + (m + 1) * (m + 1)) • f (α
      (j.succ.castSucc.contractNth (· * ·) (rotInsert (Fin.last (m + 1)) x a)))) = ∑ j : Fin m,
      (-1 : ℤ) ^ ((m + 2) * (m + 2) + (m + 1 - (↑j + 1))) • f (α (j.succ.castSucc.contractNth
      (· * ·) (rotInsert (Fin.last (m + 1)) x a))) := Finset.sum_congr rfl fun j _ ↦ by
    congr 1; refine negOnePow_eq_of_even_add ⟨(m + 1) * (m + 1) + 2 * m + 2 - (j : ℕ), ?_⟩
    have := j.isLt; zify [(by omega : (j : ℕ) ≤ m + 1), (by omega : (j : ℕ) + 1 ≤ m + 1),
      (by omega : (j : ℕ) ≤ (m + 1) * (m + 1) + 2 * m + 2)]; ring
  rw [hs0, one_smul, hs1, hs2, hsum]; abel

private lemma coboundary_cochainSection_single_mid {m : ℕ} (α : HochschildCochain R Λ (m + 1))
    (a : Fin (m + 2) → Λ) {k : Fin (m + 2)} (hk1 : 0 < (k : ℕ)) (hk2 : (k : ℕ) < m + 1)
    (f : TrivialExtensionDual R Λ) (x : Λ) :
    (hochschildCoboundaryDeg R (TrivialExtension R Λ) (m + 1) (cochainSection R Λ (m + 1) α)
        (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f))).snd x =
      (cochainSection R Λ (m + 2) (hochschildCoboundaryDeg R Λ (m + 1) α)
        (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f))).snd x := by
  have htL : (-1 : ℤ) ^ (m + 2) • (Function.update (fun i ↦ (TrivSqZeroExt.inl (a i) :
      TrivialExtension R Λ)) k (TrivSqZeroExt.inr f) 0 * cochainSection R Λ (m + 1) α
      (Fin.tail (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f)))).snd
      x = (-1 : ℤ) ^ (m + 2 + (m + 1) * (k : ℕ)) • f (α (Fin.contractNth
      (⟨m + 1 - (k : ℕ), by omega⟩ : Fin (m + 1)).castSucc (· * ·) (rotInsert k x a))) := by
    rw [coboundary_single_left_of_pos α a hk1 f x, smul_smul, ← pow_add]
  have htR := coboundary_single_right_of_lt α a hk2 f x
  have hlt (j : Fin ((k : ℕ) - 1)) := coboundary_single_mid_lt α a (k := k)
    (j := (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (m + 1))) (by dsimp; have := j.isLt; omega) f x
  have hpred : (-1 : ℤ) ^ (m + 1 - ((k : ℕ) - 1)) • (cochainSection R Λ (m + 1) α (Fin.contractNth
      (⟨(k : ℕ) - 1, by omega⟩ : Fin (m + 1)).castSucc (· * ·) (Function.update (fun i ↦
        TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f)))).snd x = (-1 : ℤ) ^ (m + 1 -
      ((k : ℕ) - 1) + (m + 1) * (k : ℕ)) • f (α (Fin.init (rotInsert k x a)) *
        a ⟨(k : ℕ) - 1, by omega⟩) := by
    rw [coboundary_single_mid_pred α a hk1 f x, smul_smul, ← pow_add]
  have hcur : (-1 : ℤ) ^ (m + 1 - ((k : ℕ) - 1 + 1)) • (cochainSection R Λ (m + 1) α
      (Fin.contractNth (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (m + 1)).castSucc (· * ·)
        (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f)))).snd x =
      (-1 : ℤ) ^ (m + 1 - ((k : ℕ) - 1 + 1) + (m + 1) * ((k : ℕ) + 1)) •
        f (a ⟨(k : ℕ) + 1, by omega⟩ * α (Fin.tail (rotInsert k x a))) := by
    rw [show (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨(k : ℕ), hk2⟩ from
      Fin.ext (by simp; omega), coboundary_single_mid_cur α a hk2 f x, smul_smul, ← pow_add]
  have hgt (j : Fin (m - (k : ℕ))) := coboundary_single_mid_gt α a (k := k)
    (j := (⟨(j : ℕ) + ((k : ℕ) - 1) + 2, by have := j.isLt; omega⟩ : Fin (m + 1)))
    (by dsimp; have := j.isLt; omega) f x
  have hrhs := cochainSection_succ_snd_update_inr (hochschildCoboundaryDeg R Λ (m + 1) α) a k f x
  rw [hrhs, hochschildCoboundaryDeg_apply (a := rotInsert k x a),
    sum_fin_split4 (by omega : (m - (k : ℕ)) + 1 + 1 + ((k : ℕ) - 1) = m + 1)]
  simp only [map_add, map_zsmul, map_sum, smul_add, Finset.smul_sum, smul_smul, ← pow_add,
    rotInsert_zero hk2, rotInsert_last hk1]; rw [hochschildCoboundaryDeg_apply]
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_sum,
    TrivialExtensionDual.add_apply, TrivialExtensionDual.zsmul_apply,
    TrivialExtensionDual.sum_apply,
    sum_fin_split4 (by omega : ((k : ℕ) - 1) + 1 + 1 + (m - (k : ℕ)) = m + 1)]
  rw [htL, htR, hpred, hcur]
  have hsum_lt : (∑ i : Fin ((k : ℕ) - 1), (-1 : ℤ) ^ (m + 1 - (i : ℕ)) • (cochainSection R Λ
      (m + 1) α (Fin.contractNth (⟨(i : ℕ), by omega⟩ : Fin (m + 1)).castSucc (· * ·)
        (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k (TrivSqZeroExt.inr f)))).snd x) =
      ∑ i : Fin ((k : ℕ) - 1), (-1 : ℤ) ^ ((m + 2) * ((k : ℕ) + 1) + (m + 1 - ((i : ℕ) +
        (m - (k : ℕ)) + 2))) • f (α (Fin.contractNth (⟨(i : ℕ) + (m - (k : ℕ)) + 2, by omega⟩ :
        Fin (m + 1)).castSucc (· * ·) (rotInsert k x a))) := Finset.sum_congr rfl fun i _ ↦ by
    rw [hlt i, smul_smul, ← pow_add, show (⟨(i : ℕ) + (m + 2 - (k : ℕ)), by omega⟩ : Fin (m + 1)) =
      ⟨(i : ℕ) + (m - (k : ℕ)) + 2, by omega⟩ from Fin.ext (by simp; omega)]
    congr 1; rw [show m + 1 - (i : ℕ) + (m + 1) * (k : ℕ) = m * (k : ℕ) + (m + 1 - (i : ℕ) +
      (k : ℕ)) by ring]; have hi := i.isLt; exact negOnePow_mid_eq (by omega)
  have hsum_gt : (∑ i : Fin (m - (k : ℕ)), (-1 : ℤ) ^ (m + 1 - ((i : ℕ) + ((k : ℕ) - 1) + 2)) •
      (cochainSection R Λ (m + 1) α (Fin.contractNth (⟨(i : ℕ) + ((k : ℕ) - 1) + 2, by omega⟩ :
        Fin (m + 1)).castSucc (· * ·) (Function.update (fun i ↦ TrivSqZeroExt.inl (a i)) k
          (TrivSqZeroExt.inr f)))).snd x) = ∑ i : Fin (m - (k : ℕ)), (-1 : ℤ) ^ ((m + 2) *
      ((k : ℕ) + 1) + (m + 1 - (i : ℕ))) • f (α (Fin.contractNth (⟨(i : ℕ), by omega⟩ :
      Fin (m + 1)).castSucc (· * ·) (rotInsert k x a))) := Finset.sum_congr rfl fun i _ ↦ by
    rw [hgt i, smul_smul, ← pow_add, show (⟨(i : ℕ) + ((k : ℕ) - 1) + 2 - ((k : ℕ) + 1),
      by omega⟩ : Fin (m + 1)) = ⟨(i : ℕ), by omega⟩ from Fin.ext (by simp; omega)]
    congr 1; rw [show m + 1 - ((i : ℕ) + ((k : ℕ) - 1) + 2) + (m + 1) * ((k : ℕ) + 1) =
      m * (k : ℕ) + (m + 1 - ((i : ℕ) + ((k : ℕ) - 1) + 2) + m + (k : ℕ) + 1) by ring]
    have hi := i.isLt; exact negOnePow_mid_eq (by omega)
  have hpred_eq : (-1 : ℤ) ^ (m + 1 - ((k : ℕ) - 1) + (m + 1) * (k : ℕ)) = (-1 : ℤ) ^ ((m + 2) *
      ((k : ℕ) + 1)) := by
    rw [show m + 1 - ((k : ℕ) - 1) + (m + 1) * (k : ℕ) =
      m * (k : ℕ) + (m + 1 - ((k : ℕ) - 1) + (k : ℕ)) by ring]
    simpa using negOnePow_mid_eq (b := 0) (by omega)
  have hcur_eq : (-1 : ℤ) ^ (m + 1 - ((k : ℕ) - 1 + 1) + (m + 1) * ((k : ℕ) + 1)) = (-1 : ℤ) ^
      ((m + 2) * ((k : ℕ) + 1) + (m + 2)) := by
    rw [show m + 1 - ((k : ℕ) - 1 + 1) + (m + 1) * ((k : ℕ) + 1) =
      m * (k : ℕ) + (m + 1 - ((k : ℕ) - 1 + 1) + m + (k : ℕ) + 1) by ring]
    exact negOnePow_mid_eq (by omega)
  have hleft_eq : (-1 : ℤ) ^ (m + 2 + (m + 1) * (k : ℕ)) = (-1 : ℤ) ^ ((m + 2) * ((k : ℕ) + 1) +
      (m + 1 - (m - (k : ℕ) + 1))) := by
    rw [show m + 2 + (m + 1) * (k : ℕ) = m * (k : ℕ) + (m + 2 + (k : ℕ)) by ring]
    exact negOnePow_mid_eq (by omega)
  have hright_eq : (-1 : ℤ) ^ ((m + 1) * ((k : ℕ) + 1)) = (-1 : ℤ) ^ ((m + 2) * ((k : ℕ) + 1) +
      (m + 1 - (m - (k : ℕ)))) := by
    rw [show (m + 1) * ((k : ℕ) + 1) = m * (k : ℕ) + (m + (k : ℕ) + 1) by ring]
    exact negOnePow_mid_eq (by omega)
  rw [hsum_lt, hsum_gt, hpred_eq, hcur_eq, hleft_eq, hright_eq, show (⟨m - (k : ℕ) + 1, by omega⟩ :
    Fin (m + 1)) = ⟨m + 1 - (k : ℕ), by omega⟩ from Fin.ext (by simp; omega)]; abel

private lemma hochschildCoboundaryDeg_cochainSection_zero (α : HochschildCochain R Λ 0) :
    hochschildCoboundaryDeg R (TrivialExtension R Λ) 0 (cochainSection R Λ 0 α) =
      cochainSection R Λ 1 (hochschildCoboundaryDeg R Λ 0 α) := by
  apply HochschildCochain.ext_apply; intro u; apply TrivSqZeroExt.ext
  · change (hochschildCoboundaryDeg R (TrivialExtension R Λ) 0 (HochschildCochain.constOfIsEmpty
      R (TrivialExtension R Λ) (TrivSqZeroExt.inl (α 0))) u).fst =
      hochschildCoboundaryDeg R Λ 0 α (fun i ↦ (u i).fst)
    rw [hochschildCoboundaryDeg_constOfIsEmpty,
      ← (HochschildCochain.constOfIsEmpty R Λ).apply_symm_apply α,
      hochschildCoboundaryDeg_constOfIsEmpty]; simp
  · apply TrivialExtensionDual.ext_apply; intro x
    change (hochschildCoboundaryDeg R (TrivialExtension R Λ) 0 (HochschildCochain.constOfIsEmpty
      R (TrivialExtension R Λ) (TrivSqZeroExt.inl (α 0))) u).snd x =
      (cochainSection R Λ 1 (hochschildCoboundaryDeg R Λ 0 α) u).snd x
    rw [hochschildCoboundaryDeg_constOfIsEmpty, cochainSection_succ_snd, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, mul_one, pow_one, neg_smul, one_smul, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.inl_mul_eq_smul, TrivSqZeroExt.mul_inl_eq_op_smul, TrivSqZeroExt.snd_smul,
      TrivialExtensionDual.sub_apply, TrivialExtensionDual.smul_apply,
      TrivialExtensionDual.op_smul_apply, MulOpposite.unop_op]
    have hrot : rotInsert (0 : Fin 1) x (fun i ↦ (u i).fst) = fun _ ↦ x := by
      funext j; rw [Fin.eq_zero j]; simpa using rotInsert_rotSlot (0 : Fin 1) x _
    rw [hrot, ← (HochschildCochain.constOfIsEmpty R Λ).apply_symm_apply α,
      hochschildCoboundaryDeg_constOfIsEmpty, HochschildCochain.constOfIsEmpty_apply,
      HochschildCochain.constOfIsEmpty_symm_apply, map_sub, neg_sub]

private lemma hochschildCoboundaryDeg_cochainSection_succ (m : ℕ)
    (α : HochschildCochain R Λ (m + 1)) : hochschildCoboundaryDeg R (TrivialExtension R Λ) (m + 1)
      (cochainSection R Λ (m + 1) α) =
      cochainSection R Λ (m + 2) (hochschildCoboundaryDeg R Λ (m + 1) α) := by
  apply HochschildCochain.toMultilinearMap_injective
  refine multilinearMap_ext_trivSqZeroExt (coboundary_cochainSection_inl α) ?_ ?_
  · intro a k f; apply TrivSqZeroExt.ext
    · simp only [HochschildCochain.coe_toMultilinearMap]
      rw [coboundary_cochainSection_fst, cochainSection_succ_fst]
    · ext x; simp only [HochschildCochain.coe_toMultilinearMap]
      by_cases hk0 : (k : ℕ) = 0
      · have hk_eq : k = 0 := Fin.ext hk0; subst hk_eq
        exact coboundary_cochainSection_single_zero α a f x
      · by_cases hk_last : (k : ℕ) = m + 1
        · have hk_eq : k = Fin.last (m + 1) := Fin.ext hk_last; subst hk_eq
          exact coboundary_cochainSection_single_last α a f x
        · exact coboundary_cochainSection_single_mid α a (Nat.pos_of_ne_zero hk0)
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk_last) f x
  · intro u hu; exact ⟨coboundary_cochainSection_eq_zero_of_two_fst_zero α u hu,
      cochainSection_succ_eq_zero_of_two_fst_zero _ u hu⟩

/-- **Cochain-map compatibility of `cochainSection`**: `cochainSection` commutes with the
Hochschild coboundary in every degree `n`. -/
theorem hochschildCoboundaryDeg_cochainSection (n : ℕ) (α : HochschildCochain R Λ n) :
    hochschildCoboundaryDeg R (TrivialExtension R Λ) n (cochainSection R Λ n α) =
      cochainSection R Λ (n + 1) (hochschildCoboundaryDeg R Λ n α) :=
  match n with
  | 0 => hochschildCoboundaryDeg_cochainSection_zero α
  | m + 1 => hochschildCoboundaryDeg_cochainSection_succ m α

/-- `cochainSection` maps degree-`n` cocycles of `Λ` to degree-`n` cocycles of
`TrivialExtension R Λ`. -/
theorem hochschildCoboundaryDeg_cochainSection_eq_zero {n : ℕ} {α : HochschildCochain R Λ n}
    (hα : hochschildCoboundaryDeg R Λ n α = 0) :
    hochschildCoboundaryDeg R (TrivialExtension R Λ) n (cochainSection R Λ n α) = 0 := by
  rw [hochschildCoboundaryDeg_cochainSection, hα, map_zero]

end CoboundarySection

section CohomologySurjectivity

variable (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ]

/-- **[AGST16, Theorem A]**: for every commutative ring `R` and associative unital `R`-algebra `Λ`,
the graded algebra homomorphism `cohomologyRetractHom` from `HH^*(TrivialExtension R Λ)` to
`HH^*(Λ)` induced by `(fstHom R Λ, inlAlgHom R Λ)` is surjective. -/
theorem cohomologyRetractHom_trivialExtension_surjective : Function.Surjective
    (cohomologyRetractHom (fstHom R Λ) (inlAlgHom R Λ) (fstHom_comp_inlAlgHom R Λ)) := by
  classical
  let φ := cohomologyRetractHom (fstHom R Λ) (inlAlgHom R Λ) (fstHom_comp_inlAlgHom R Λ); intro y
  have hy : y = ∑ p ∈ (DirectSum.decompose (hochschildCohomologyGrading R Λ) y).support,
      (DirectSum.decompose (hochschildCohomologyGrading R Λ) y p : HochschildCohomology R Λ) :=
    (DirectSum.sum_support_decompose (hochschildCohomologyGrading R Λ) y).symm
  have hhom : ∀ (p : ℤ) (z : HochschildCohomology R Λ),
      z ∈ hochschildCohomologyGrading R Λ p → ∃ x, φ x = z := by
    intro p z hz; cases p with
    | negSucc k =>
      exact ⟨0, by rw [map_zero, HochschildCohomology.eq_zero_of_mem_grading_negSucc k hz]⟩
    | ofNat n =>
      obtain ⟨α, hα, rfl⟩ := HochschildCohomology.exists_mkDeg_of_mem_grading n hz
      refine ⟨HochschildCohomology.mkDeg n (cochainSection R Λ n α)
        (hochschildCoboundaryDeg_cochainSection_eq_zero hα), ?_⟩
      rw [cohomologyRetractHom_mkDeg]; congr 1; exact retractMap_cochainSection n α
  choose s hs using fun p : (DirectSum.decompose (hochschildCohomologyGrading R Λ) y).support ↦
    hhom p.val _ (DirectSum.decompose (hochschildCohomologyGrading R Λ) y p.val).property
  refine ⟨∑ p ∈ (DirectSum.decompose (hochschildCohomologyGrading R Λ) y).support.attach, s p, ?_⟩
  rw [map_sum]; conv_rhs => rw [hy]
  rw [← Finset.sum_attach (DirectSum.decompose (hochschildCohomologyGrading R Λ) y).support fun p ↦
    (DirectSum.decompose (hochschildCohomologyGrading R Λ) y p : HochschildCohomology R Λ)]
  exact Finset.sum_congr rfl fun p _ ↦ hs p

/-- For every degree `n : ℕ`, the degree-`n` cohomology retraction
`HH^n(TrivialExtension R Λ) →ₗ[R] HH^n(Λ)` is surjective. -/
theorem cohomologyRetractDegHom_trivialExtension_surjective (n : ℕ) : Function.Surjective
    (cohomologyRetractDegHom (fstHom R Λ) (inlAlgHom R Λ) (fstHom_comp_inlAlgHom R Λ) n) := by
  intro q; induction q using Submodule.Quotient.induction_on with | H α =>
  refine ⟨Submodule.Quotient.mk ⟨cochainSection R Λ n α.val,
    hochschildCoboundaryDeg_cochainSection_eq_zero α.property⟩, ?_⟩
  rw [cohomologyRetractDegHom_mk]; exact congrArg Submodule.Quotient.mk
    (Subtype.ext (retractMap_cochainSection n α.val))

/-- The induced graded algebra homomorphism `cohomologyRetractModNilHom` modulo the homogeneous
nilpotence ideal from `HH^*(TrivialExtension R Λ)/𝒩` to `HH^*(Λ)/𝒩` is surjective. -/
theorem cohomologyRetractModNilHom_trivialExtension_surjective : Function.Surjective
    (cohomologyRetractModNilHom (fstHom R Λ) (inlAlgHom R Λ) (fstHom_comp_inlAlgHom R Λ)) :=
  cohomologyRetractModNilHom_surjective (fstHom R Λ) (inlAlgHom R Λ) (fstHom_comp_inlAlgHom R Λ)
    (cohomologyRetractHom_trivialExtension_surjective R Λ)

/-- **Transfer of non-finite-generation to trivial extensions**: if `HH^*(Λ)/𝒩` is not of finite
type as an `R`-algebra, then `HH^*(TrivialExtension R Λ)/𝒩` is not of finite type as an
`R`-algebra. -/
theorem not_finiteType_trivialExtension_modNil_of_not_finiteType (hnot : ¬ Algebra.FiniteType R
    (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Λ))) :
    ¬ Algebra.FiniteType R (GradedAlgebra.ModHomogeneousNilpotent
      (hochschildCohomologyGrading R (TrivialExtension R Λ))) :=
  not_finiteType_modHomogeneousNilpotent_of_cohomologyRetract_surjective (fstHom R Λ)
    (inlAlgHom R Λ) (fstHom_comp_inlAlgHom R Λ)
    (cohomologyRetractHom_trivialExtension_surjective R Λ) hnot

end CohomologySurjectivity

section Witnesses

/-- **Concrete witness (`TrivialExtension ℚ ℚ`)**: `TrivialExtension ℚ ℚ` is nontrivial and
finite-dimensional over `ℚ`, carries the symmetric Frobenius functional `frobeniusFunctional ℚ ℚ`,
is quasi-Frobenius and two-sided self-injective, and its cohomology retraction onto `HH^*(ℚ) ≅ ℚ`
is surjective. -/
theorem trivialExtension_rat_witness : Nontrivial (TrivialExtension ℚ ℚ) ∧
    FiniteDimensional ℚ (TrivialExtension ℚ ℚ) ∧
    (frobeniusFunctional ℚ ℚ).IsSymmetricFrobeniusFunctional ∧
    Ring.IsQuasiFrobenius (TrivialExtension ℚ ℚ) ∧ Ring.IsSelfInjective (TrivialExtension ℚ ℚ) ∧
    Function.Surjective (cohomologyRetractHom (fstHom ℚ ℚ) (inlAlgHom ℚ ℚ)
      (fstHom_comp_inlAlgHom ℚ ℚ)) ∧ Function.Surjective
      ((hochschildCohomologySelfAlgEquiv ℚ).symm.toAlgHom.comp (cohomologyRetractHom (fstHom ℚ ℚ)
        (inlAlgHom ℚ ℚ) (fstHom_comp_inlAlgHom ℚ ℚ)).toAlgHom) :=
  ⟨inferInstance, inferInstance, isSymmetricFrobeniusFunctional_frobeniusFunctional ℚ ℚ,
    isQuasiFrobenius_trivialExtension ℚ ℚ, isSelfInjective_trivialExtension ℚ ℚ,
    cohomologyRetractHom_trivialExtension_surjective ℚ ℚ,
    (hochschildCohomologySelfAlgEquiv ℚ).symm.surjective.comp
      (cohomologyRetractHom_trivialExtension_surjective ℚ ℚ)⟩

/-- **Noncommutative finite-dimensional witness (`TrivialExtension ℚ (Matrix (Fin 2) (Fin 2) ℚ)`)**:
the trivial extension of `Matrix (Fin 2) (Fin 2) ℚ` is a noncommutative finite-dimensional
quasi-Frobenius two-sided self-injective `ℚ`-algebra with symmetric Frobenius functional and
surjective Hochschild cohomology retraction. -/
theorem trivialExtension_matrix_two_rat_witness :
    (∃ x y : TrivialExtension ℚ (Matrix (Fin 2) (Fin 2) ℚ), x * y ≠ y * x) ∧
      FiniteDimensional ℚ (TrivialExtension ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      (frobeniusFunctional ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsSymmetricFrobeniusFunctional ∧
      Ring.IsQuasiFrobenius (TrivialExtension ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      Ring.IsSelfInjective (TrivialExtension ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      Function.Surjective (cohomologyRetractHom (fstHom ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (inlAlgHom ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (fstHom_comp_inlAlgHom ℚ (Matrix (Fin 2) (Fin 2) ℚ))) := by
  refine ⟨⟨inlAlgHom ℚ _ (Matrix.of ![![0, 1], ![0, 0]]),
      inlAlgHom ℚ _ (Matrix.of ![![0, 0], ![1, 0]]), fun h ↦ ?_⟩, inferInstance,
    isSymmetricFrobeniusFunctional_frobeniusFunctional ℚ _, isQuasiFrobenius_trivialExtension ℚ _,
    isSelfInjective_trivialExtension ℚ _, cohomologyRetractHom_trivialExtension_surjective ℚ _⟩
  have hfst := congrArg (fun z : TrivialExtension ℚ (Matrix (Fin 2) (Fin 2) ℚ) ↦ z.fst 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hfst
end Witnesses
end TrivialExtension

end RingTheory
