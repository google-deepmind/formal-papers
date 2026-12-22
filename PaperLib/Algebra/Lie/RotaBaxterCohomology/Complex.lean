module

public import PaperLib.Algebra.Lie.RotaBaxterCohomology.Modules
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
import Mathlib.Tactic.FinCases

/-!
# Cochain Complex of Relative Rota–Baxter Lie Algebras

Over an arbitrary commutative ring `R`, this module constructs the cochain complex
`LieAlgebra.RelRotaBaxter.Cohomology.Cochain` and coboundary operator `d` of a relative
Rota–Baxter Lie algebra `(A, V, T)` with coefficients in a representation
`rep : LieAlgebra.RelRotaBaxter.Rep T S` on `S : M →ₗ[R] B`, proves `d ∘ d = 0` (`d_d`,
`d_comp_d`), packages `cochainComplex` and `cohomology`, and provides explicit low-degree
evaluation formulas for `deltaB`, `deltaM`, `partialOp`, `hB`, `hM`, `hT`, and `d`.

## Main declarations

* `LieAlgebra.RelRotaBaxter.Cohomology.Cochain`: the `n`-cochain `R`-module `𝒞ⁿ(𝒜, ℬ)`.
* `LieAlgebra.RelRotaBaxter.Cohomology.deltaB`, `deltaM`, `partialOp`, `hB`, `hM`, `hT`, `d`:
  components of the relative Rota–Baxter coboundary operator `𝒟_R`.
* `LieAlgebra.RelRotaBaxter.Cohomology.d_d`, `d_comp_d`, `cochainComplex`, `cohomology`: the
  cochain complex identity `𝒟_R² = 0` and cohomology objects.
* `LieAlgebra.RelRotaBaxter.Cohomology.deltaB_zero_apply`, `deltaB_one_apply`,
  `deltaM_zero_apply`, `deltaM_one_apply`, `partialOp_one_apply`: explicit degree-`1` and
  degree-`2` differential evaluations.

## References

* Qinxiu Sun, Qianwen Zhu, *Non-abelian extensions of relative Rota-Baxter Lie algebras and
  Wells type exact sequences*, arXiv:2404.02752 (2024) (source licensed under CC BY 4.0).
-/

public section

universe uR uA uV uB uM

namespace LieAlgebra.RelRotaBaxter.Cohomology

open Fin AlternatingMap TauCeti.LieModule.Cohomology

section CochainModule

/-- The `n`-cochain module `𝒞ⁿ(𝒜, ℬ)` of a relative Rota–Baxter Lie algebra.
In degree `0` it is trivial, in degree `1` it is `(A [⋀^Fin 1]→ₗ[R] B) × (A [⋀^Fin 0]→ₗ[R]
(V →ₗ[R] M))`, and in degree `n ≥ 2` it includes the operator cochain `(V [⋀^Fin (n-1)]→ₗ[R] B)`.
-/
@[expose] def Cochain (R : Type uR) (A : Type uA) (V : Type uV) (B : Type uB) (M : Type uM)
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M] :
    ℕ → Type (max uA uV uB uM)
  | 0 => PUnit.{max uA uV uB uM + 1}
  | 1 => (A [⋀^Fin 1]→ₗ[R] B) × (A [⋀^Fin 0]→ₗ[R] (V →ₗ[R] M))
  | k + 2 =>
      ((A [⋀^Fin (k + 2)]→ₗ[R] B) × (A [⋀^Fin (k + 1)]→ₗ[R] (V →ₗ[R] M))) ×
        (V [⋀^Fin (k + 1)]→ₗ[R] B)

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

instance instAddCommGroupCochain (n : ℕ) : AddCommGroup (Cochain R A V B M n) :=
  match n with
  | 0 => inferInstanceAs (AddCommGroup PUnit.{max uA uV uB uM + 1})
  | 1 => inferInstanceAs
      (AddCommGroup ((A [⋀^Fin 1]→ₗ[R] B) × (A [⋀^Fin 0]→ₗ[R] (V →ₗ[R] M))))
  | k + 2 => inferInstanceAs
      (AddCommGroup (((A [⋀^Fin (k + 2)]→ₗ[R] B) × (A [⋀^Fin (k + 1)]→ₗ[R] (V →ₗ[R] M))) ×
        (V [⋀^Fin (k + 1)]→ₗ[R] B)))

instance instModuleCochain (n : ℕ) : Module R (Cochain R A V B M n) :=
  match n with
  | 0 => inferInstanceAs (Module R PUnit.{max uA uV uB uM + 1})
  | 1 => inferInstanceAs
      (Module R ((A [⋀^Fin 1]→ₗ[R] B) × (A [⋀^Fin 0]→ₗ[R] (V →ₗ[R] M))))
  | k + 2 => inferInstanceAs
      (Module R (((A [⋀^Fin (k + 2)]→ₗ[R] B) × (A [⋀^Fin (k + 1)]→ₗ[R] (V →ₗ[R] M))) ×
        (V [⋀^Fin (k + 1)]→ₗ[R] B)))

@[simp]
theorem cochain_one_add_fst (c₁ c₂ : Cochain R A V B M 1) :
    (c₁ + c₂).1 = c₁.1 + c₂.1 := by rfl

@[simp]
theorem cochain_one_add_snd (c₁ c₂ : Cochain R A V B M 1) :
    (c₁ + c₂).2 = c₁.2 + c₂.2 := by rfl

@[simp]
theorem cochain_one_smul_fst (r : R) (c : Cochain R A V B M 1) :
    (r • c).1 = r • c.1 := by rfl

@[simp]
theorem cochain_one_smul_snd (r : R) (c : Cochain R A V B M 1) :
    (r • c).2 = r • c.2 := by rfl

@[simp]
theorem cochain_succ_add_fst {k : ℕ} (c₁ c₂ : Cochain R A V B M (k + 2)) :
    (c₁ + c₂).1 = c₁.1 + c₂.1 := by rfl

@[simp]
theorem cochain_succ_add_snd {k : ℕ} (c₁ c₂ : Cochain R A V B M (k + 2)) :
    (c₁ + c₂).2 = c₁.2 + c₂.2 := by rfl

@[simp]
theorem cochain_succ_smul_fst {k : ℕ} (r : R) (c : Cochain R A V B M (k + 2)) :
    (r • c).1 = r • c.1 := by rfl

@[simp]
theorem cochain_succ_smul_snd {k : ℕ} (r : R) (c : Cochain R A V B M (k + 2)) :
    (r • c).2 = r • c.2 := by rfl

end CochainModule

section OperatorHomotopy

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

private def compT (T : V →ₗ[R] A) (k : ℕ) :
    (A [⋀^Fin k]→ₗ[R] B) →ₗ[R] (V [⋀^Fin k]→ₗ[R] B) where
  toFun f := f.compLinearMap T
  map_add' _ _ := AlternatingMap.ext fun _ ↦ rfl
  map_smul' _ _ := AlternatingMap.ext fun _ ↦ rfl

/-- The `B`-component of `h_T`, mapping `f_B` to `(-1)^{k+1} (f_B ∘ T^{k+1})`. -/
def hB (T : V →ₗ[R] A) (k : ℕ) :
    (A [⋀^Fin (k + 1)]→ₗ[R] B) →ₗ[R] (V [⋀^Fin (k + 1)]→ₗ[R] B) :=
  ((-1 : ℤ) ^ (k + 1)) • compT T (k + 1)

@[simp]
theorem hB_apply (T : V →ₗ[R] A) (k : ℕ) (fB : A [⋀^Fin (k + 1)]→ₗ[R] B)
    (v : Fin (k + 1) → V) :
    hB T k fB v = (-1 : ℤ) ^ (k + 1) • fB (T ∘ v) := by rfl

private def sEval (T : V →ₗ[R] A) (S : M →ₗ[R] B) (k : ℕ)
    (fM : A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) : V →ₗ[R] (V [⋀^Fin k]→ₗ[R] B) where
  toFun u := (S ∘ₗ LinearMap.applyₗ u).compAlternatingMap (fM.compLinearMap T)
  map_add' u₁ u₂ := AlternatingMap.ext fun w ↦ by
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.applyₗ_apply_apply, map_add, add_apply]
  map_smul' c u := AlternatingMap.ext fun w ↦ by
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.applyₗ_apply_apply, map_smul, RingHom.id_apply, smul_apply]

@[simp]
private theorem sEval_apply (T : V →ₗ[R] A) (S : M →ₗ[R] B) (k : ℕ)
    (fM : A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) (u : V) (w : Fin k → V) :
    sEval T S k fM u w = S (fM (fun j ↦ T (w j)) u) := rfl

private theorem tail_vecCons {α : Type*} {n : ℕ} (u : α) (w : Fin n → α) :
    tail (Matrix.vecCons u w) = w := rfl

private theorem removeNth_succ_vecCons {α : Type*} {n : ℕ} (i : Fin (n + 1)) (u : α)
    (w : Fin (n + 1) → α) :
    i.succ.removeNth (Matrix.vecCons u w) = Matrix.vecCons u (i.removeNth w) := by
  ext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp [Fin.removeNth, Fin.succAbove]; split_ifs <;> rfl

private def hMAux (T : V →ₗ[R] A) (S : M →ₗ[R] B) :
    (k : ℕ) → (A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) ↦ V) B
  | 0 =>
    { toFun fM :=
        { toFun := fun v ↦ S (fM ![] (v 0))
          map_update_add' := fun _ i x y ↦ by
            have hi : i = 0 := Fin.ext (by omega)
            subst hi
            simp
          map_update_smul' := fun _ i c x ↦ by
            have hi : i = 0 := Fin.ext (by omega)
            subst hi
            simp }
      map_add' _ _ := MultilinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := MultilinearMap.ext fun _ ↦ by simp }
  | k + 1 =>
    { toFun fM :=
        (toMultilinearMapLM ∘ₗ sEval T S (k + 1) fM - hMAux T S k ∘ₗ fM.curryLeft ∘ₗ T).uncurryLeft
      map_add' f₁ f₂ := MultilinearMap.ext fun v ↦ by
        simp only [LinearMap.uncurryLeft_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          toMultilinearMapLM_apply, sub_apply, add_apply, AlternatingMap.coe_multilinearMap,
          sEval_apply, curryLeft_add, LinearMap.add_apply, map_add]
        abel
      map_smul' c f := MultilinearMap.ext fun v ↦ by
        simp only [LinearMap.uncurryLeft_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          toMultilinearMapLM_apply, sub_apply, smul_apply, AlternatingMap.coe_multilinearMap,
          sEval_apply, curryLeft_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub] }

private theorem hMAux_zero_apply (T : V →ₗ[R] A) (S : M →ₗ[R] B)
    (fM : A [⋀^Fin 0]→ₗ[R] (V →ₗ[R] M)) (v : Fin 1 → V) :
    hMAux T S 0 fM v = S (fM ![] (v 0)) := rfl

private theorem hMAux_succ_apply (T : V →ₗ[R] A) (S : M →ₗ[R] B) {k : ℕ}
    (fM : A [⋀^Fin (k + 1)]→ₗ[R] (V →ₗ[R] M)) (v : Fin (k + 2) → V) :
    hMAux T S (k + 1) fM v =
      S (fM (fun j ↦ T (tail v j)) (v 0)) -
        hMAux T S k (fM.curryLeft (T (v 0))) (tail v) := by
  simp [hMAux, LinearMap.uncurryLeft_apply]

private theorem hMAux_map_eq_zero_of_eq (T : V →ₗ[R] A) (S : M →ₗ[R] B) :
    ∀ (k : ℕ) (fM : A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) (v : Fin (k + 1) → V) (i j : Fin (k + 1)),
      v i = v j → i ≠ j → hMAux T S k fM v = 0 := by
  intro k
  induction k with
  | zero =>
    intro fM v i j _ hij
    exact absurd (Fin.ext (by omega)) hij
  | succ k ih =>
    intro fM v i j hv hij
    let D : (A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) →ₗ[R] V [⋀^Fin (k + 1)]→ₗ[R] B :=
      { toFun η := ⟨hMAux T S k η, ih η⟩
        map_add' η₁ η₂ := by ext w; simp
        map_smul' c η := by ext w; simp }
    let g : V →ₗ[R] V [⋀^Fin (k + 1)]→ₗ[R] B := sEval T S (k + 1) fM - D ∘ₗ fM.curryLeft ∘ₗ T
    have hg : ∀ u, (g u).curryLeft u = 0 := by
      intro u
      ext w
      have hD : D (fM.curryLeft (T u)) (Matrix.vecCons u w) =
          S (fM (fun j ↦ T (Matrix.vecCons u w j)) u) := by
        cases k with
        | zero =>
          change hMAux T S 0 (fM.curryLeft (T u)) (Matrix.vecCons u w) = _
          rw [hMAux_zero_apply]
          simp only [Matrix.cons_val_zero, curryLeft_apply_apply]
          have harg : Matrix.vecCons (T u) ![] = fun l : Fin 1 ↦ T (Matrix.vecCons u w l) := by
            ext l
            cases l using Fin.cases with
            | zero => rfl
            | succ l => exact Fin.elim0 l
          rw [harg]
        | succ m =>
          change hMAux T S (m + 1) (fM.curryLeft (T u)) (Matrix.vecCons u w) = _
          rw [hMAux_succ_apply]
          simp only [Matrix.cons_val_zero, tail_vecCons, curryLeft_same, _root_.map_zero,
            zero_apply, sub_zero, curryLeft_apply_apply]
          have harg : Matrix.vecCons (T u) (fun j ↦ T (w j)) =
              fun l ↦ T (Matrix.vecCons u w l) := by
            ext l
            cases l using Fin.cases <;> rfl
          rw [harg]
      simp only [g, curryLeft_apply_apply, LinearMap.sub_apply, LinearMap.comp_apply, sub_apply,
        sEval_apply, hD, sub_self, zero_apply]
    have h := (uncurryLeft g hg).map_eq_zero_of_eq v hv hij
    simpa [g, D, uncurryLeft_apply, hMAux_succ_apply] using h

/-- The `M`-component of `h_T`, mapping `f_M` to
`(v₀, …, v_k) ↦ ∑ i, (-1)^i • S (f_M (T (i.removeNth v)) (v i))`. -/
def hM (T : V →ₗ[R] A) (S : M →ₗ[R] B) (k : ℕ) :
    (A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) →ₗ[R] (V [⋀^Fin (k + 1)]→ₗ[R] B) where
  toFun fM := ⟨hMAux T S k fM, hMAux_map_eq_zero_of_eq T S k fM⟩
  map_add' _ _ := AlternatingMap.ext fun _ ↦ by simp
  map_smul' _ _ := AlternatingMap.ext fun _ ↦ by simp

@[simp]
theorem hM_zero_apply (T : V →ₗ[R] A) (S : M →ₗ[R] B) (fM : A [⋀^Fin 0]→ₗ[R] (V →ₗ[R] M))
    (v : Fin 1 → V) : hM T S 0 fM v = S (fM ![] (v 0)) :=
  hMAux_zero_apply T S fM v

private theorem curryLeft_hM (T : V →ₗ[R] A) (S : M →ₗ[R] B) {k : ℕ}
    (fM : A [⋀^Fin (k + 1)]→ₗ[R] (V →ₗ[R] M)) (u : V) :
    (hM T S (k + 1) fM).curryLeft u =
      sEval T S (k + 1) fM u - hM T S k (fM.curryLeft (T u)) := by
  ext w
  change hMAux T S (k + 1) fM (Matrix.vecCons u w) = _
  rw [hMAux_succ_apply]
  simp only [Matrix.cons_val_zero, tail_vecCons, sub_apply, sEval_apply]
  rfl

theorem hM_apply (T : V →ₗ[R] A) (S : M →ₗ[R] B) :
    ∀ (k : ℕ) (fM : A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) (v : Fin (k + 1) → V),
      hM T S k fM v =
        ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • S (fM (fun j ↦ T (i.removeNth v j)) (v i)) := by
  intro k
  induction k with
  | zero =>
    intro fM v
    rw [hM_zero_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_zsmul]
    rw [Subsingleton.elim (fun j : Fin 0 ↦ T ((0 : Fin 1).removeNth v j)) ![]]
  | succ k ih =>
    intro fM v
    obtain ⟨u, w, rfl⟩ : ∃ u w, v = Matrix.vecCons u w := ⟨v 0, tail v, (cons_self_tail v).symm⟩
    rw [← curryLeft_apply_apply, curryLeft_hM, sub_apply, sEval_apply, ih]
    rw [Fin.sum_univ_succ (f := fun i : Fin (k + 2) ↦
      (-1 : ℤ) ^ (i : ℕ) • S (fM (fun j ↦ T (i.removeNth (Matrix.vecCons u w) j))
        (Matrix.vecCons u w i)))]
    simp only [val_zero, pow_zero, one_zsmul, Matrix.cons_val_zero, removeNth_zero, tail_vecCons,
      val_succ, pow_succ, mul_neg, mul_one, Matrix.cons_val_succ, removeNth_succ_vecCons,
      neg_zsmul, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 2
    rw [curryLeft_apply_apply]
    refine congrArg (fun xs ↦ fM xs (w i)) (funext fun j ↦ ?_)
    cases j using Fin.cases <;> rfl

/-- The connecting map `h_T = h_B + h_M` from `A`-cochains to `V`-cochains. -/
def hT (T : V →ₗ[R] A) (S : M →ₗ[R] B) (k : ℕ) :
    ((A [⋀^Fin (k + 1)]→ₗ[R] B) × (A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M))) →ₗ[R]
      (V [⋀^Fin (k + 1)]→ₗ[R] B) :=
  hB T k ∘ₗ LinearMap.fst R _ _ + hM T S k ∘ₗ LinearMap.snd R _ _

@[simp]
theorem hT_apply (T : V →ₗ[R] A) (S : M →ₗ[R] B) (k : ℕ)
    (p : (A [⋀^Fin (k + 1)]→ₗ[R] B) × (A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M))) :
    hT T S k p = hB T k p.1 + hM T S k p.2 := by rfl

end OperatorHomotopy

section RepBDelta

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM}
  [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V] [LieRingModule A V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

private def toRepB (rep : Rep T S) (k : ℕ) :
    (A [⋀^Fin k]→ₗ[R] B) ≃ₗ[R] (A [⋀^Fin k]→ₗ[R] RepB rep) where
  toFun f := (RepB.equiv (rep := rep)).symm.toLinearMap.compAlternatingMap f
  invFun f := (RepB.equiv (rep := rep)).toLinearMap.compAlternatingMap f
  left_inv f := AlternatingMap.ext fun _ ↦ by simp
  right_inv f := AlternatingMap.ext fun _ ↦ by simp
  map_add' _ _ := AlternatingMap.ext fun _ ↦ by simp
  map_smul' _ _ := AlternatingMap.ext fun _ ↦ by simp

@[simp]
private theorem toRepB_apply (rep : Rep T S) (k : ℕ) (f : A [⋀^Fin k]→ₗ[R] B)
    (xs : Fin k → A) : toRepB rep k f xs = ⟨f xs⟩ := by
  simp [toRepB]

@[simp]
private theorem toRepB_symm_apply (rep : Rep T S) (k : ℕ) (f : A [⋀^Fin k]→ₗ[R] RepB rep)
    (xs : Fin k → A) : (toRepB rep k).symm f xs = (f xs).val := by
  simp [toRepB]

private theorem curryLeft_toRepB (rep : Rep T S) {k : ℕ} (f : A [⋀^Fin (k + 1)]→ₗ[R] B) (x : A) :
    (toRepB rep (k + 1) f).curryLeft x = toRepB rep k (f.curryLeft x) := by
  ext xs
  simp

private def toHomMod (rep : Rep T S) (k : ℕ) :
    (A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) ≃ₗ[R] (A [⋀^Fin k]→ₗ[R] HomMod rep) where
  toFun f := (HomMod.equiv (rep := rep)).symm.toLinearMap.compAlternatingMap f
  invFun f := (HomMod.equiv (rep := rep)).toLinearMap.compAlternatingMap f
  left_inv f := AlternatingMap.ext fun _ ↦ by simp
  right_inv f := AlternatingMap.ext fun _ ↦ by simp
  map_add' _ _ := AlternatingMap.ext fun _ ↦ by simp
  map_smul' _ _ := AlternatingMap.ext fun _ ↦ by simp

@[simp]
private theorem toHomMod_apply (rep : Rep T S) (k : ℕ)
    (f : A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) (xs : Fin k → A) :
    toHomMod rep k f xs = ⟨f xs⟩ := by
  simp [toHomMod]

@[simp]
private theorem toHomMod_symm_apply (rep : Rep T S) (k : ℕ)
    (f : A [⋀^Fin k]→ₗ[R] HomMod rep) (xs : Fin k → A) :
    (toHomMod rep k).symm f xs = (f xs).toLinearMap := by
  simp [toHomMod]

private theorem curryLeft_toHomMod (rep : Rep T S) {k : ℕ}
    (f : A [⋀^Fin (k + 1)]→ₗ[R] (V →ₗ[R] M)) (x : A) :
    (toHomMod rep (k + 1) f).curryLeft x = toHomMod rep k (f.curryLeft x) := by
  ext xs v
  simp

private def toIndB (rep : Rep T S) (k : ℕ) :
    (V [⋀^Fin k]→ₗ[R] B) ≃ₗ[R] (InducedLie T [⋀^Fin k]→ₗ[R] InducedRepB rep) where
  toFun η := ((InducedRepB.equiv (rep := rep)).symm.toLinearMap).compAlternatingMap
    (η.compLinearMap (InducedLie.equiv (T := T)).toLinearMap)
  invFun η := (InducedRepB.equiv (rep := rep)).toLinearMap.compAlternatingMap
    (η.compLinearMap (InducedLie.equiv (T := T)).symm.toLinearMap)
  left_inv η := AlternatingMap.ext fun _ ↦ by simp
  right_inv η := AlternatingMap.ext fun _ ↦ by simp
  map_add' _ _ := AlternatingMap.ext fun _ ↦ by simp
  map_smul' _ _ := AlternatingMap.ext fun _ ↦ by simp

@[simp]
private theorem toIndB_apply (rep : Rep T S) (k : ℕ) (η : V [⋀^Fin k]→ₗ[R] B)
    (us : Fin k → InducedLie T) :
    toIndB rep k η us = ⟨η (fun i ↦ (us i).val)⟩ := by
  simp [toIndB]

@[simp]
private theorem toIndB_symm_apply (rep : Rep T S) (k : ℕ)
    (η : InducedLie T [⋀^Fin k]→ₗ[R] InducedRepB rep) (vs : Fin k → V) :
    (toIndB rep k).symm η vs = (η (fun i ↦ ⟨vs i⟩)).val := by
  simp [toIndB]

private theorem curryLeft_toIndB (rep : Rep T S) {k : ℕ}
    (η : V [⋀^Fin (k + 1)]→ₗ[R] B) (u : InducedLie T) :
    (toIndB rep (k + 1) η).curryLeft u = toIndB rep k (η.curryLeft u.val) := by
  ext us
  simp only [curryLeft_apply_apply, toIndB_apply]
  congr 2
  ext i
  cases i using Fin.cases <;> rfl

private theorem curryLeft_toRepB_symm (rep : Rep T S) {k : ℕ}
    (f : A [⋀^Fin (k + 1)]→ₗ[R] RepB rep) (x : A) :
    ((toRepB rep (k + 1)).symm f).curryLeft x = (toRepB rep k).symm (f.curryLeft x) := by
  ext xs
  simp

private theorem curryLeft_toHomMod_symm (rep : Rep T S) {k : ℕ}
    (f : A [⋀^Fin (k + 1)]→ₗ[R] HomMod rep) (x : A) :
    ((toHomMod rep (k + 1)).symm f).curryLeft x = (toHomMod rep k).symm (f.curryLeft x) := by
  ext xs v
  simp

private theorem curryLeft_toIndB_symm (rep : Rep T S) {k : ℕ}
    (η : InducedLie T [⋀^Fin (k + 1)]→ₗ[R] InducedRepB rep) (u : InducedLie T) :
    ((toIndB rep (k + 1)).symm η).curryLeft u.val = (toIndB rep k).symm (η.curryLeft u) := by
  ext w
  simp only [curryLeft_apply_apply, toIndB_symm_apply]
  refine congrArg (fun xs ↦ (η xs).val) (funext fun i ↦ ?_)
  cases i using Fin.cases <;> rfl

private lemma repB_val_sum {ι : Type*} (rep : Rep T S) (s : Finset ι) (f : ι → RepB rep) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  simpa only [LinearEquiv.coe_toLinearMap, RepB.equiv_apply] using
    map_sum (RepB.equiv (rep := rep)).toLinearMap f s

private lemma homMod_toLinearMap_sum {ι : Type*} (rep : Rep T S) (s : Finset ι)
    (f : ι → HomMod rep) :
    (∑ i ∈ s, f i).toLinearMap = ∑ i ∈ s, (f i).toLinearMap := by
  simpa only [LinearEquiv.coe_toLinearMap, HomMod.equiv_apply] using
    map_sum (HomMod.equiv (rep := rep)).toLinearMap f s

private lemma homMod_toLinearMap_zsmul (rep : Rep T S) (c : ℤ) (f : HomMod rep) :
    (c • f).toLinearMap = c • f.toLinearMap := by
  simpa only [HomMod.equiv_apply] using map_zsmul (HomMod.equiv (rep := rep)) c f

private lemma inducedRepB_val_sum {ι : Type*} (rep : Rep T S) (s : Finset ι)
    (f : ι → InducedRepB rep) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  simpa only [LinearEquiv.coe_toLinearMap, InducedRepB.equiv_apply] using
    map_sum (InducedRepB.equiv (rep := rep)).toLinearMap f s

private lemma inducedRepB_val_zsmul (rep : Rep T S) (c : ℤ) (b : InducedRepB rep) :
    (c • b).val = c • b.val := by
  simpa only [InducedRepB.equiv_apply] using map_zsmul (InducedRepB.equiv (rep := rep)) c b

/-- The `B`-component Chevalley–Eilenberg differential `δ_B` on `A`-cochains. -/
def deltaB (rep : Rep T S) (k : ℕ) :
    (A [⋀^Fin (k + 1)]→ₗ[R] B) →ₗ[R] (A [⋀^Fin (k + 2)]→ₗ[R] B) :=
  (toRepB rep (k + 2)).symm.toLinearMap ∘ₗ
    TauCeti.LieModule.Cohomology.d R A (RepB rep) (k + 1) ∘ₗ
    (toRepB rep (k + 1)).toLinearMap

private theorem deltaB_comp_deltaB (rep : Rep T S) (k : ℕ) (fB : A [⋀^Fin (k + 1)]→ₗ[R] B) :
    deltaB rep (k + 1) (deltaB rep k fB) = 0 := by
  simp [deltaB, TauCeti.LieModule.Cohomology.d_d]

private theorem toRepB_symm_lie_toRepB (rep : Rep T S) (k : ℕ)
    (x : A) (fB : A [⋀^Fin k]→ₗ[R] B) (xs : Fin k → A) :
    ((toRepB rep k).symm ⁅x, toRepB rep k fB⁆) xs =
      rep.rhoB x (fB xs) - ∑ j : Fin k, fB (Function.update xs j ⁅x, xs j⁆) := by
  simp [AlternatingMap.lie_apply, repB_val_sum]

/-- Explicit degree-`1` evaluation of `deltaB`. -/
theorem deltaB_zero_apply (rep : Rep T S) (fB : A [⋀^Fin 1]→ₗ[R] B) (x y : A) :
    deltaB rep 0 fB ![x, y] = rep.rhoB x (fB ![y]) - rep.rhoB y (fB ![x]) - fB ![⁅x, y⁆] := by
  have hd := congrArg (fun ω ↦ (ω x y).val)
    (TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one
      (R := R) (L := A) (M := RepB rep) (toRepB rep 1 fB))
  simpa [deltaB] using hd

/-- Explicit degree-`2` evaluation of `deltaB`. -/
theorem deltaB_one_apply (rep : Rep T S) (fB : A [⋀^Fin 2]→ₗ[R] B) (x y z : A) :
    deltaB rep 1 fB ![x, y, z] =
      rep.rhoB x (fB ![y, z]) + rep.rhoB z (fB ![x, y]) - rep.rhoB y (fB ![x, z]) -
        fB ![⁅x, y⁆, z] - fB ![⁅y, z⁆, x] + fB ![⁅x, z⁆, y] := by
  have hd := congrArg (·.val)
    (TauCeti.LieModule.Cohomology.d₂₃_twoCochainEquiv (R := R) (L := A) (M := RepB rep)
      (toRepB rep 2 fB) x y z)
  rw [_root_.LieModule.Cohomology.d₂₃_apply] at hd
  simp only [RepB.val_add, RepB.val_sub, RepB.val_lie, twoCochainEquiv_apply, toRepB_apply] at hd
  have hev : deltaB rep 1 fB ![x, y, z] =
      (TauCeti.LieModule.Cohomology.d R A (RepB rep) 2 (toRepB rep 2 fB) ![x, y, z]).val := by
    simp [deltaB]
  rw [hev, ← hd]
  abel

end RepBDelta

section Complex

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM}
  [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V] [LieRingModule A V] [LieModule R A V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

private def muPull (rep : Rep T S) (k : ℕ) :
    (A [⋀^Fin k]→ₗ[R] B) →ₗ[R] (A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) :=
  (toHomMod rep k).symm.toLinearMap ∘ₗ
    LinearMap.compAlternatingMapₗ R (muHom rep).toLinearMap ∘ₗ
    (toRepB rep k).toLinearMap

@[simp]
private theorem muPull_apply (rep : Rep T S) (k : ℕ) (fB : A [⋀^Fin k]→ₗ[R] B)
    (xs : Fin k → A) (v : V) : muPull rep k fB xs v = rep.mu v (fB xs) := by
  simp [muPull]

@[simp]
private theorem curryLeft_muPull (rep : Rep T S) {k : ℕ}
    (fB : A [⋀^Fin (k + 1)]→ₗ[R] B) (x : A) :
    (muPull rep (k + 1) fB).curryLeft x = muPull rep k (fB.curryLeft x) := by
  ext xs v
  simp

/-- The `Hom(V, M)`-component differential `δ_M(f_B, f_M) = d_M f_M + (-1)^{k+1} μ^* f_B`. -/
def deltaM (rep : Rep T S) (k : ℕ) :
    ((A [⋀^Fin (k + 1)]→ₗ[R] B) × (A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M))) →ₗ[R]
      (A [⋀^Fin (k + 1)]→ₗ[R] (V →ₗ[R] M)) :=
  ((toHomMod rep (k + 1)).symm.toLinearMap ∘ₗ
      TauCeti.LieModule.Cohomology.d R A (HomMod rep) k ∘ₗ
      (toHomMod rep k).toLinearMap) ∘ₗ LinearMap.snd R _ _ +
    ((-1 : ℤ) ^ (k + 1)) • (muPull rep (k + 1) ∘ₗ LinearMap.fst R _ _)

/-- The induced-Lie Chevalley–Eilenberg differential `∂` on `V`-cochains with values in `B`. -/
def partialOp [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (k : ℕ) :
    (V [⋀^Fin k]→ₗ[R] B) →ₗ[R] (V [⋀^Fin (k + 1)]→ₗ[R] B) :=
  (toIndB rep (k + 1)).symm.toLinearMap ∘ₗ
    TauCeti.LieModule.Cohomology.d R (InducedLie T) (InducedRepB rep) k ∘ₗ
    (toIndB rep k).toLinearMap

private lemma partialOp_comp_partialOp [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    (k : ℕ) (η : V [⋀^Fin k]→ₗ[R] B) :
    partialOp rep (k + 1) (partialOp rep k η) = 0 := by
  simp [partialOp, TauCeti.LieModule.Cohomology.d_d]

/-- The relative Rota–Baxter coboundary operator `𝒟_R : 𝒞ⁿ →ₗ[R] 𝒞ⁿ⁺¹`. -/
def d [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    (n : ℕ) → Cochain R A V B M n →ₗ[R] Cochain R A V B M (n + 1)
  | 0 => 0
  | 1 =>
    { toFun c := ((deltaB rep 0 c.1, deltaM rep 0 c), hT T S 0 c)
      map_add' _ _ := Prod.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) (map_add _ _ _)
      map_smul' _ _ := Prod.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) (map_smul _ _ _) }
  | k + 2 =>
    { toFun c :=
        ((deltaB rep (k + 1) c.1.1, deltaM rep (k + 1) c.1),
          partialOp rep (k + 1) c.2 + hT T S (k + 1) c.1)
      map_add' c₁ c₂ := by
        have h11 : (c₁ + c₂).1.1 = c₁.1.1 + c₂.1.1 := rfl
        have h1 : (c₁ + c₂).1 = c₁.1 + c₂.1 := rfl
        have h2 : (c₁ + c₂).2 = c₁.2 + c₂.2 := rfl
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change deltaB rep (k + 1) (c₁ + c₂).1.1 =
              deltaB rep (k + 1) c₁.1.1 + deltaB rep (k + 1) c₂.1.1
          rw [h11, map_add]
        · change deltaM rep (k + 1) (c₁ + c₂).1 =
              deltaM rep (k + 1) c₁.1 + deltaM rep (k + 1) c₂.1
          rw [h1, map_add]
        · change partialOp rep (k + 1) (c₁ + c₂).2 + hT T S (k + 1) (c₁ + c₂).1 =
              (partialOp rep (k + 1) c₁.2 + hT T S (k + 1) c₁.1) +
                (partialOp rep (k + 1) c₂.2 + hT T S (k + 1) c₂.1)
          rw [h2, h1, map_add, map_add]
          abel
      map_smul' r c := by
        have h11 : (r • c).1.1 = r • c.1.1 := rfl
        have h1 : (r • c).1 = r • c.1 := rfl
        have h2 : (r • c).2 = r • c.2 := rfl
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change deltaB rep (k + 1) (r • c).1.1 = r • deltaB rep (k + 1) c.1.1
          rw [h11, map_smul]
        · change deltaM rep (k + 1) (r • c).1 = r • deltaM rep (k + 1) c.1
          rw [h1, map_smul]
        · change partialOp rep (k + 1) (r • c).2 + hT T S (k + 1) (r • c).1 =
              r • (partialOp rep (k + 1) c.2 + hT T S (k + 1) c.1)
          rw [h2, h1, map_smul, map_smul, smul_add] }

@[simp]
theorem d_zero_eq [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (c : Cochain R A V B M 0) :
    d rep 0 c = 0 := by rfl

@[simp]
theorem d_one_fst_fst [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (c : Cochain R A V B M 1) :
    (d rep 1 c).1.1 = deltaB rep 0 c.1 := by rfl

@[simp]
theorem d_one_fst_snd [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (c : Cochain R A V B M 1) :
    (d rep 1 c).1.2 = deltaM rep 0 c := by rfl

@[simp]
theorem d_one_snd [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (c : Cochain R A V B M 1) :
    (d rep 1 c).2 = hT T S 0 c := by rfl

@[simp]
theorem d_succ_fst_fst [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (k : ℕ)
    (c : Cochain R A V B M (k + 2)) : (d rep (k + 2) c).1.1 = deltaB rep (k + 1) c.1.1 := by rfl

@[simp]
theorem d_succ_fst_snd [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (k : ℕ)
    (c : Cochain R A V B M (k + 2)) : (d rep (k + 2) c).1.2 = deltaM rep (k + 1) c.1 := by rfl

@[simp]
theorem d_succ_snd [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (k : ℕ)
    (c : Cochain R A V B M (k + 2)) :
    (d rep (k + 2) c).2 = partialOp rep (k + 1) c.2 + hT T S (k + 1) c.1 := by rfl

/-- Explicit degree-`0` evaluation of `deltaM`. -/
theorem deltaM_zero_apply (rep : Rep T S) (fB : A [⋀^Fin 1]→ₗ[R] B)
    (fM : A [⋀^Fin 0]→ₗ[R] (V →ₗ[R] M)) (x : A) (v : V) :
    deltaM rep 0 (fB, fM) ![x] v =
      -rep.mu v (fB ![x]) + rep.rhoM x (fM ![] v) - fM ![] ⁅x, v⁆ := by
  have hd := congrArg (fun g ↦ g.toLinearMap v)
    (TauCeti.LieModule.Cohomology.d_zero_apply (R := R) (L := A) (M := HomMod rep)
      (toHomMod rep 0 fM) ![x])
  simp only [deltaM, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    add_apply, toHomMod_symm_apply]
  rw [hd]
  simp [muPull_apply]
  abel

/-- Explicit degree-`1` evaluation of `deltaM`. -/
theorem deltaM_one_apply (rep : Rep T S) (fB : A [⋀^Fin 2]→ₗ[R] B)
    (fM : A [⋀^Fin 1]→ₗ[R] (V →ₗ[R] M)) (x y : A) (v : V) :
    deltaM rep 1 (fB, fM) ![x, y] v =
      -fM ![⁅x, y⁆] v + rep.mu v (fB ![x, y]) + rep.rhoM x (fM ![y] v) -
        rep.rhoM y (fM ![x] v) + fM ![x] ⁅y, v⁆ - fM ![y] ⁅x, v⁆ := by
  have hd := congrArg (fun t ↦ (t x y).toLinearMap v)
    (TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one (R := R) (L := A) (M := HomMod rep)
      (toHomMod rep 1 fM))
  simp only [deltaM, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, LinearEquiv.coe_toLinearMap,
    show (1 + 1 : ℕ) = 2 from rfl, show (-1 : ℤ) ^ 2 = 1 from rfl, one_zsmul,
    add_apply, muPull_apply, toHomMod_symm_apply]
  have hhd : ((TauCeti.LieModule.Cohomology.d R A (HomMod rep) 1
      (toHomMod rep 1 fM)) ![x, y]).toLinearMap v =
      (TauCeti.LieModule.Cohomology.twoCochainEquiv R A (HomMod rep)
        (TauCeti.LieModule.Cohomology.d R A (HomMod rep) 1
          (toHomMod rep 1 fM)) x y).toLinearMap v := by
    simp
  rw [hhd, hd]
  simp
  abel

/-- Explicit degree-`1` evaluation of `partialOp`. -/
theorem partialOp_one_apply [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    (θ : V [⋀^Fin 1]→ₗ[R] B) (v₁ v₂ : V) :
    partialOp rep 1 θ ![v₁, v₂] =
      rep.rhoB (T v₁) (θ ![v₂]) - rep.rhoB (T v₂) (θ ![v₁]) -
        S (rep.mu v₁ (θ ![v₂]) - rep.mu v₂ (θ ![v₁])) - θ ![⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆] := by
  have hd := congrArg (fun c ↦ (c ⟨v₁⟩ ⟨v₂⟩).val)
    (TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one
      (R := R) (L := InducedLie T) (M := InducedRepB rep) (toIndB rep 1 θ))
  have hhd : (TauCeti.LieModule.Cohomology.d R (InducedLie T) (InducedRepB rep) 1
      (toIndB rep 1 θ) ![⟨v₁⟩, ⟨v₂⟩]).val =
      (TauCeti.LieModule.Cohomology.twoCochainEquiv R (InducedLie T) (InducedRepB rep)
        (TauCeti.LieModule.Cohomology.d R (InducedLie T) (InducedRepB rep) 1
          (toIndB rep 1 θ)) ⟨v₁⟩ ⟨v₂⟩).val := by
    simp
  have hvec : (fun i : Fin 2 ↦ (⟨![v₁, v₂] i⟩ : InducedLie T)) = ![⟨v₁⟩, ⟨v₂⟩] := by
    ext i; fin_cases i <;> rfl
  have hp : partialOp rep 1 θ ![v₁, v₂] =
      rep.rhoB (T v₁) (θ ![v₂]) - S (rep.mu v₁ (θ ![v₂])) -
        (rep.rhoB (T v₂) (θ ![v₁]) - S (rep.mu v₂ (θ ![v₁]))) -
        θ ![⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆] := by
    have h1 (a : V) : (fun _ : Fin 1 ↦ a) = ![a] := by ext i; fin_cases i; rfl
    simp only [partialOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toIndB_symm_apply,
      hvec]
    rw [hhd, hd]
    simp [_root_.LieModule.Cohomology.d₁₂_apply_apply, h1]
  rw [hp, map_sub]
  abel

private theorem d_toRepB_muHom (rep : Rep T S) (k : ℕ) (fB : A [⋀^Fin k]→ₗ[R] B) :
    TauCeti.LieModule.Cohomology.d R A (HomMod rep) k
        (LinearMap.compAlternatingMapₗ R (muHom rep).toLinearMap (toRepB rep k fB)) =
      LinearMap.compAlternatingMapₗ R (muHom rep).toLinearMap
        (TauCeti.LieModule.Cohomology.d R A (RepB rep) k (toRepB rep k fB)) := by
  induction k with
  | zero =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ AlternatingMap.ext fun _ ↦ ?_)
    ext v
    simp [curryLeft_d_zero, rep.mu_lie]
  | succ k ih =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_d_succ]
    have hcomp : (LinearMap.compAlternatingMapₗ R (muHom rep).toLinearMap
        (TauCeti.LieModule.Cohomology.d R A (RepB rep) (k + 1)
          (toRepB rep (k + 1) fB))).curryLeft x =
        LinearMap.compAlternatingMapₗ R (muHom rep).toLinearMap
          ((TauCeti.LieModule.Cohomology.d R A (RepB rep) (k + 1)
            (toRepB rep (k + 1) fB)).curryLeft x) := by
      ext ys v; rfl
    rw [hcomp, curryLeft_d_succ]
    have hcur : (LinearMap.compAlternatingMapₗ R (muHom rep).toLinearMap
        (toRepB rep (k + 1) fB)).curryLeft x =
        LinearMap.compAlternatingMapₗ R (muHom rep).toLinearMap
          (toRepB rep k (fB.curryLeft x)) := by
      ext ys v; simp [curryLeft_toRepB]
    rw [hcur, ih (fB.curryLeft x)]
    ext ys v
    simp only [sub_apply, AlternatingMap.lie_apply, LinearMap.compAlternatingMapₗ_apply,
      LinearMap.compAlternatingMap_apply, LieModuleHom.coe_toLinearMap, HomMod.toLinearMap_sub,
      HomMod.toLinearMap_lie_apply, muHom_apply, RepB.val_lie, map_sub, map_sum,
      LinearMap.sub_apply, homMod_toLinearMap_sum, LinearMap.sum_apply, curryLeft_toRepB,
      toRepB_apply, rep.mu_lie]
    abel

private theorem deltaM_deltaB_deltaM (rep : Rep T S) (k : ℕ)
    (fB : A [⋀^Fin (k + 1)]→ₗ[R] B) (fM : A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) :
    deltaM rep (k + 1) (deltaB rep k fB, deltaM rep k (fB, fM)) = 0 := by
  simp only [deltaM, deltaB, muPull, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.snd_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    map_add, LinearEquiv.apply_symm_apply, map_zsmul]
  rw [TauCeti.LieModule.Cohomology.d_d, _root_.map_zero, zero_add, d_toRepB_muHom]
  have hlin : (-1 : ℤ) ^ (k + 2) = -((-1 : ℤ) ^ (k + 1)) := by ring
  rw [hlin, neg_zsmul, add_neg_cancel]

private theorem partial_hT_zero [hT_op : LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    (fB : A [⋀^Fin 1]→ₗ[R] B) (fM : A [⋀^Fin 0]→ₗ[R] (V →ₗ[R] M)) :
    partialOp rep 1 (hB T 0 fB + hM T S 0 fM) + hB T 1 (deltaB rep 0 fB) +
        hM T S 1 (deltaM rep 0 (fB, fM)) = 0 := by
  ext v
  obtain ⟨u, w, rfl⟩ : ∃ u w, v = ![u, w] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  have hT1 (z : V) : T ∘ ![z] = ![T z] := by ext i; fin_cases i; rfl
  have hpart : partialOp rep 1 (hB T 0 fB + hM T S 0 fM) ![u, w] =
      (rep.rhoB (T u) (-fB ![T w] + S (fM ![] w)) - S (rep.mu u (-fB ![T w] + S (fM ![] w)))) -
        (rep.rhoB (T w) (-fB ![T u] + S (fM ![] u)) - S (rep.mu w (-fB ![T u] + S (fM ![] u)))) -
        (-fB ![T (⁅T u, w⁆ - ⁅T w, u⁆)] + S (fM ![] (⁅T u, w⁆ - ⁅T w, u⁆))) := by
    rw [partialOp_one_apply]
    simp [hB_apply, hT1, map_sub]
    abel
  have hb : hB T 1 (deltaB rep 0 fB) ![u, w] =
      rep.rhoB (T u) (fB ![T w]) - rep.rhoB (T w) (fB ![T u]) - fB ![⁅T u, T w⁆] := by
    have hcomp : T ∘ ![u, w] = ![T u, T w] := by ext i; fin_cases i <;> rfl
    simp only [hB_apply, show (1 + 1 : ℕ) = 2 from rfl, show (-1 : ℤ) ^ 2 = 1 from rfl,
      one_zsmul, hcomp, deltaB_zero_apply]
  have hm : hM T S 1 (deltaM rep 0 (fB, fM)) ![u, w] =
      S (rep.rhoM (T w) (fM ![] u) - fM ![] ⁅T w, u⁆ - rep.mu u (fB ![T w])) -
        S (rep.rhoM (T u) (fM ![] w) - fM ![] ⁅T u, w⁆ - rep.mu w (fB ![T u])) := by
    have hrem0 : (1 : Fin 2).removeNth ![u, w] = ![u] := by ext i; fin_cases i; rfl
    have hrem1 : (0 : Fin 2).removeNth ![u, w] = ![w] := by ext i; fin_cases i; rfl
    have hTu : (fun j : Fin 1 ↦ T (![u] j)) = ![T u] := by ext i; fin_cases i; rfl
    have hTw : (fun j : Fin 1 ↦ T (![w] j)) = ![T w] := by ext i; fin_cases i; rfl
    rw [hM_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Matrix.cons_val_zero,
      Fin.val_one, pow_one, neg_zsmul, Matrix.cons_val_one, hrem1, hrem0, hTw, hTu,
      deltaM_zero_apply]
    abel_nf
  rw [add_apply, add_apply, zero_apply, hpart, hb, hm]
  simp only [hT_op.map_lie_relRotaBaxter, map_add, map_sub, map_neg,
    rep.rhoB_op u (fM ![] w), rep.rhoB_op w (fM ![] u)]
  abel

private theorem toIndB_symm_lie_toIndB [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (k : ℕ)
    (u : V) (η : V [⋀^Fin k]→ₗ[R] B) (w : Fin k → V) :
    ((toIndB rep k).symm ⁅(⟨u⟩ : InducedLie T), toIndB rep k η⁆) w =
      rep.rhoB (T u) (η w) - S (rep.mu u (η w)) -
        ∑ j : Fin k, η (Function.update w j (⁅T u, w j⁆ - ⁅T (w j), u⁆)) := by
  simp only [toIndB_symm_apply, AlternatingMap.lie_apply, toIndB_apply, InducedRepB.val_sub,
    InducedRepB.val_lie, inducedRepB_val_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ congrArg η (funext fun l ↦ ?_)
  rcases eq_or_ne l j with rfl | hlj
  · simp
  · simp [Function.update_of_ne hlj]

private theorem toHomMod_symm_lie_toHomMod (rep : Rep T S) (k : ℕ)
    (x : A) (fM : A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)) (xs : Fin k → A) (v : V) :
    ((toHomMod rep k).symm ⁅x, toHomMod rep k fM⁆) xs v =
      rep.rhoM x (fM xs v) - fM xs ⁅x, v⁆ -
        ∑ j : Fin k, fM (Function.update xs j ⁅x, xs j⁆) v := by
  simp [AlternatingMap.lie_apply, homMod_toLinearMap_sum]

private theorem removeNth_update_eq {α : Type*} {n : ℕ} (i : Fin (n + 1)) (w : Fin (n + 1) → α)
    (x : α) : i.removeNth (Function.update w i x) = i.removeNth w := by
  ext k
  exact Function.update_of_ne (i.succAbove_ne k) _ _

private theorem removeNth_update_succAbove {α : Type*} {n : ℕ} (i : Fin (n + 1))
    (k : Fin n) (w : Fin (n + 1) → α) (x : α) :
    i.removeNth (Function.update w (i.succAbove k) x) = Function.update (i.removeNth w) k x := by
  ext j
  rcases eq_or_ne j k with rfl | hjk
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, Function.update_of_ne hjk,
      Function.update_of_ne ((i.succAbove_right_injective.ne) hjk)]

private theorem partial_sEval_add_hM_deltaM_step [hT_op : LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (m : ℕ) (fB : A [⋀^Fin (m + 2)]→ₗ[R] B)
    (fM : A [⋀^Fin (m + 1)]→ₗ[R] (V →ₗ[R] M)) (u : V) (w : Fin (m + 2) → V) :
    (((toIndB rep (m + 2)).symm ⁅(⟨u⟩ : InducedLie T), toIndB rep (m + 2) (hM T S (m + 1) fM)⁆)
        w -
      partialOp rep (m + 1) (sEval T S (m + 1) fM u) w) +
      (sEval T S (m + 2) (deltaM rep (m + 1) (fB, fM)) u w -
        hM T S (m + 1) ((toHomMod rep (m + 1)).symm ⁅T u, toHomMod rep (m + 1) fM⁆) w) =
      (-1 : ℤ) ^ (m + 2) • S (rep.mu u (fB (T ∘ w))) := by
  have h1 := toIndB_symm_lie_toIndB rep (m + 2) u (hM T S (m + 1) fM) w
  have hpart : partialOp rep (m + 1) (sEval T S (m + 1) fM u) w =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (rep.rhoB (T (w i)) (S (fM (T ∘ i.removeNth w) u)) -
          S (rep.mu (w i) (S (fM (T ∘ i.removeNth w) u)))) +
      ∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        S (fM (T ∘ Matrix.vecCons (⁅T (w i.castSucc), w j.succ⁆ -
          ⁅T (w j.succ), w i.castSucc⁆) (j.removeNth (i.castSucc.removeNth w))) u) := by
    have hd := congrArg (·.val)
      (TauCeti.LieModule.Cohomology.d_succ_apply (R := R) (L := InducedLie T)
        (M := InducedRepB rep) (n := m) (toIndB rep (m + 1) (sEval T S (m + 1) fM u))
        (fun i ↦ ⟨w i⟩))
    have heq : partialOp rep (m + 1) (sEval T S (m + 1) fM u) w =
        (TauCeti.LieModule.Cohomology.d R (InducedLie T) (InducedRepB rep) (m + 1)
          (toIndB rep (m + 1) (sEval T S (m + 1) fM u)) (fun i ↦ ⟨w i⟩)).val := by
      simp [partialOp]
    rw [heq, hd, InducedRepB.val_add]
    simp_rw [inducedRepB_val_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inducedRepB_val_zsmul, InducedRepB.val_lie, toIndB_apply, sEval_apply]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inducedRepB_val_zsmul, toIndB_apply]
      dsimp only
      rw [sEval_apply]
      congr 2
      refine congrArg (fun xs ↦ fM xs u) (funext fun l ↦ ?_)
      cases l using Fin.cases with
      | zero => simp [InducedLie.val_lie]
      | succ l => rfl
  have hdm : sEval T S (m + 2) (deltaM rep (m + 1) (fB, fM)) u w =
      S (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (rep.rhoM (T (w i)) (fM (T ∘ i.removeNth w) u) - fM (T ∘ i.removeNth w) ⁅T (w i), u⁆) +
        ∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          fM (Matrix.vecCons ⁅T (w i.castSucc), T (w j.succ)⁆
            (j.removeNth (i.castSucc.removeNth (T ∘ w)))) u) +
        (-1 : ℤ) ^ (m + 2) • S (rep.mu u (fB (T ∘ w))) := by
    have hd := congrArg (fun g ↦ g.toLinearMap u)
      (TauCeti.LieModule.Cohomology.d_succ_apply (R := R) (L := A) (M := HomMod rep) (n := m)
        (toHomMod rep (m + 1) fM) (fun j ↦ T (w j)))
    simp only [sEval_apply, deltaM, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      add_apply, smul_apply, toHomMod_symm_apply, muPull_apply]
    rw [map_add (f := S), map_zsmul (f := S)]
    congr 1
    refine congrArg S ?_
    rw [hd, HomMod.toLinearMap_add, LinearMap.add_apply]
    simp_rw [homMod_toLinearMap_sum, LinearMap.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [homMod_toLinearMap_zsmul, LinearMap.smul_apply, HomMod.toLinearMap_lie_apply,
        toHomMod_apply]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [homMod_toLinearMap_zsmul, LinearMap.smul_apply, toHomMod_apply]
      rfl
  have hlieM : hM T S (m + 1) ((toHomMod rep (m + 1)).symm ⁅T u, toHomMod rep (m + 1) fM⁆) w =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        S (rep.rhoM (T u) (fM (T ∘ i.removeNth w) (w i)) -
          fM (T ∘ i.removeNth w) ⁅T u, w i⁆ -
          ∑ k : Fin (m + 1),
            fM (Function.update (T ∘ i.removeNth w) k ⁅T u, T (i.removeNth w k)⁆) (w i)) := by
    rw [hM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toHomMod_symm_lie_toHomMod]
    rfl
  have hpair : (∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        S (fM (T ∘ Matrix.vecCons (⁅T (w i.castSucc), w j.succ⁆ -
          ⁅T (w j.succ), w i.castSucc⁆) (j.removeNth (i.castSucc.removeNth w))) u)) =
      S (∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        fM (Matrix.vecCons ⁅T (w i.castSucc), T (w j.succ)⁆
          (j.removeNth (i.castSucc.removeNth (T ∘ w)))) u) := by
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    refine congrArg (fun xs ↦ fM xs u) (funext fun l ↦ ?_)
    cases l using Fin.cases with
    | zero => simp [hT_op.map_lie_relRotaBaxter]
    | succ l => rfl
  have hdiag : (∑ j : Fin (m + 2),
        hM T S (m + 1) fM (Function.update w j (⁅T u, w j⁆ - ⁅T (w j), u⁆))) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (S (fM (T ∘ i.removeNth w) (⁅T u, w i⁆ - ⁅T (w i), u⁆)) +
          ∑ k : Fin (m + 1),
            S (fM (Function.update (T ∘ i.removeNth w) k ⁅T u, T (i.removeNth w k)⁆) (w i))) := by
    simp_rw [hM_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Function.update_self, removeNth_update_eq, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : i.succAbove k ≠ i := i.succAbove_ne k
    rw [Function.update_of_ne hne.symm, removeNth_update_succAbove]
    congr 2
    refine congrArg (fun xs ↦ fM xs (w i)) (funext fun l ↦ ?_)
    rcases eq_or_ne l k with rfl | hlk
    · simp [hT_op.map_lie_relRotaBaxter, Fin.removeNth_apply]
    · simp [Function.update_of_ne hlk]
  have hrhoB : rep.rhoB (T u) (hM T S (m + 1) fM w) - S (rep.mu u (hM T S (m + 1) fM w)) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        S (rep.rhoM (T u) (fM (T ∘ i.removeNth w) (w i))) := by
    rw [hM_apply, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, map_zsmul, ← smul_sub, rep.rhoB_op, add_sub_cancel_right]
    rfl
  have hsingle : (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (rep.rhoB (T (w i)) (S (fM (T ∘ i.removeNth w) u)) -
          S (rep.mu (w i) (S (fM (T ∘ i.removeNth w) u))))) =
      S (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        rep.rhoM (T (w i)) (fM (T ∘ i.removeNth w) u)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_zsmul, rep.rhoB_op (w i) (fM (T ∘ i.removeNth w) u)]
    abel_nf
  rw [h1, hpart, hdm, hlieM, hpair, hdiag, hrhoB, map_add (f := S)]
  have hs_split : S (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (rep.rhoM (T (w i)) (fM (T ∘ i.removeNth w) u) - fM (T ∘ i.removeNth w) ⁅T (w i), u⁆)) =
      S (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • rep.rhoM (T (w i)) (fM (T ∘ i.removeNth w) u)) -
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • S (fM (T ∘ i.removeNth w) ⁅T (w i), u⁆) := by
    simp only [smul_sub, Finset.sum_sub_distrib, map_sub, map_sum, map_zsmul]
  rw [hs_split, ← hsingle]
  simp only [map_sub, map_sum, map_zsmul, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

private theorem comp_vecCons {α β : Type*} {n : ℕ} (f : α → β) (a : α) (w : Fin n → α) :
    f ∘ Matrix.vecCons a w = Matrix.vecCons (f a) (f ∘ w) := by
  ext i
  cases i using Fin.cases <;> rfl

private theorem partial_hT_add_hT_delta [hT_op : LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) :
    ∀ (k : ℕ) (fB : A [⋀^Fin (k + 1)]→ₗ[R] B) (fM : A [⋀^Fin k]→ₗ[R] (V →ₗ[R] M)),
      partialOp rep (k + 1) (hB T k fB + hM T S k fM) + hB T (k + 1) (deltaB rep k fB) +
        hM T S (k + 1) (deltaM rep k (fB, fM)) = 0 := by
  intro k
  induction k with
  | zero => exact fun fB fM ↦ partial_hT_zero rep fB fM
  | succ m ih =>
    intro fB fM
    refine curryLeft_injective (LinearMap.ext fun u ↦ ?_)
    rw [curryLeft_zero]
    have hih := ih (fB.curryLeft (T u)) (fM.curryLeft (T u))
    have hcur_p : (partialOp rep (m + 2) (hB T (m + 1) fB + hM T S (m + 1) fM)).curryLeft u =
        ((toIndB rep (m + 2)).symm ⁅(⟨u⟩ : InducedLie T),
            toIndB rep (m + 2) (hB T (m + 1) fB)⁆ +
          (toIndB rep (m + 2)).symm ⁅(⟨u⟩ : InducedLie T),
            toIndB rep (m + 2) (hM T S (m + 1) fM)⁆) -
          (partialOp rep (m + 1) (sEval T S (m + 1) fM u) -
            partialOp rep (m + 1) (hB T m (fB.curryLeft (T u)) +
              hM T S m (fM.curryLeft (T u)))) := by
      have hleft := congrArg (toIndB rep (m + 2)).symm
        (TauCeti.LieModule.Cohomology.curryLeft_d_succ (R := R) (L := InducedLie T)
          (M := InducedRepB rep) (n := m + 1)
          (toIndB rep (m + 2) (hB T (m + 1) fB + hM T S (m + 1) fM)) ⟨u⟩)
      have heq : (partialOp rep (m + 2) (hB T (m + 1) fB + hM T S (m + 1) fM)).curryLeft u =
          (toIndB rep (m + 2)).symm ((TauCeti.LieModule.Cohomology.d R (InducedLie T)
            (InducedRepB rep) (m + 2)
            (toIndB rep (m + 2) (hB T (m + 1) fB + hM T S (m + 1) fM))).curryLeft ⟨u⟩) := by
        exact curryLeft_toIndB_symm rep _ ⟨u⟩
      have hcur_hb : (hB T (m + 1) fB).curryLeft u = -hB T m (fB.curryLeft (T u)) := by
        ext w
        simp [curryLeft_apply_apply, hB_apply, comp_vecCons, pow_succ]
      have hcur_tot : (hB T (m + 1) fB + hM T S (m + 1) fM).curryLeft u =
          sEval T S (m + 1) fM u - (hB T m (fB.curryLeft (T u)) +
            hM T S m (fM.curryLeft (T u))) := by
        rw [curryLeft_add, LinearMap.add_apply, hcur_hb, curryLeft_hM]
        abel
      have hpart_eq : (toIndB rep (m + 2)).symm
          (TauCeti.LieModule.Cohomology.d R (InducedLie T) (InducedRepB rep) (m + 1)
            ((toIndB rep (m + 2) (hB T (m + 1) fB + hM T S (m + 1) fM)).curryLeft ⟨u⟩)) =
          partialOp rep (m + 1) ((hB T (m + 1) fB + hM T S (m + 1) fM).curryLeft u) := by
        rw [curryLeft_toIndB]
        rfl
      rw [heq, hleft, map_sub, hpart_eq, hcur_tot, map_add, lie_add, map_add, map_sub]
    have hcur_b : (hB T (m + 2) (deltaB rep (m + 1) fB)).curryLeft u =
        -((-1 : ℤ) ^ (m + 2)) •
            compT T (m + 2) ((toRepB rep (m + 2)).symm ⁅T u, toRepB rep (m + 2) fB⁆) +
          hB T (m + 1) (deltaB rep m (fB.curryLeft (T u))) := by
      have hleft := congrArg (toRepB rep (m + 2)).symm
        (TauCeti.LieModule.Cohomology.curryLeft_d_succ (R := R) (L := A) (M := RepB rep)
          (n := m + 1) (toRepB rep (m + 2) fB) (T u))
      have heq : (deltaB rep (m + 1) fB).curryLeft (T u) =
          (toRepB rep (m + 2)).symm ((TauCeti.LieModule.Cohomology.d R A (RepB rep) (m + 2)
            (toRepB rep (m + 2) fB)).curryLeft (T u)) :=
        curryLeft_toRepB_symm rep _ (T u)
      ext w
      have hsign : (-1 : ℤ) ^ (m + 3) = -((-1 : ℤ) ^ (m + 2)) := by ring
      rw [curryLeft_apply_apply, hB_apply, comp_vecCons]
      change (-1 : ℤ) ^ (m + 3) • (deltaB rep (m + 1) fB).curryLeft (T u) (T ∘ w) = _
      rw [heq, hleft, map_sub, sub_apply, hsign, neg_zsmul, smul_sub, sub_eq_add_neg, neg_add,
        neg_neg]
      simp only [add_apply, smul_apply, compT, LinearMap.coe_mk, AddHom.coe_mk,
        compLinearMap_apply]
      have hb' : (-1 : ℤ) ^ (m + 2) • ((toRepB rep (m + 2)).symm
            (TauCeti.LieModule.Cohomology.d R A (RepB rep) (m + 1)
              ((toRepB rep (m + 2) fB).curryLeft (T u)))) (T ∘ w) =
          hB T (m + 1) (deltaB rep m (fB.curryLeft (T u))) w := by
        simp [hB_apply, deltaB, curryLeft_toRepB]
      rw [hb']
      simp only [neg_zsmul, Function.comp_def]
    have hcur_m : (hM T S (m + 2) (deltaM rep (m + 1) (fB, fM))).curryLeft u =
        sEval T S (m + 2) (deltaM rep (m + 1) (fB, fM)) u -
          hM T S (m + 1) ((toHomMod rep (m + 1)).symm ⁅T u, toHomMod rep (m + 1) fM⁆) +
          hM T S (m + 1) (deltaM rep m (fB.curryLeft (T u), fM.curryLeft (T u))) := by
      rw [curryLeft_hM]
      have hcur_d : (deltaM rep (m + 1) (fB, fM)).curryLeft (T u) =
          (toHomMod rep (m + 1)).symm ⁅T u, toHomMod rep (m + 1) fM⁆ -
            deltaM rep m (fB.curryLeft (T u), fM.curryLeft (T u)) := by
        have hleft := congrArg (toHomMod rep (m + 1)).symm
          (TauCeti.LieModule.Cohomology.curryLeft_d_succ (R := R) (L := A) (M := HomMod rep)
            (n := m) (toHomMod rep (m + 1) fM) (T u))
        have hd_eq : ((toHomMod rep (m + 2)).symm (TauCeti.LieModule.Cohomology.d R A
            (HomMod rep) (m + 1) (toHomMod rep (m + 1) fM))).curryLeft (T u) =
            (toHomMod rep (m + 1)).symm ((TauCeti.LieModule.Cohomology.d R A (HomMod rep)
              (m + 1) (toHomMod rep (m + 1) fM)).curryLeft (T u)) :=
          curryLeft_toHomMod_symm rep _ (T u)
        have hcur_zsmul (c : ℤ) (g : A [⋀^Fin (m + 2)]→ₗ[R] (V →ₗ[R] M)) (x : A) :
            (c • g).curryLeft x = c • g.curryLeft x := by
          ext xs v; simp
        have hdm_sub : deltaM rep (m + 1) (fB, fM) =
            (toHomMod rep (m + 2)).symm (TauCeti.LieModule.Cohomology.d R A (HomMod rep)
              (m + 1) (toHomMod rep (m + 1) fM)) +
              (-1 : ℤ) ^ (m + 2) • muPull rep (m + 2) fB := rfl
        have hdm_sub' : deltaM rep m (fB.curryLeft (T u), fM.curryLeft (T u)) =
            (toHomMod rep (m + 1)).symm (TauCeti.LieModule.Cohomology.d R A (HomMod rep)
              m (toHomMod rep m (fM.curryLeft (T u)))) +
              (-1 : ℤ) ^ (m + 1) • muPull rep (m + 1) (fB.curryLeft (T u)) := rfl
        rw [hdm_sub, curryLeft_add, LinearMap.add_apply, hcur_zsmul, hd_eq, hleft, map_sub,
          curryLeft_toHomMod, curryLeft_muPull, hdm_sub']
        have hsign : (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) := by ring
        ext xs v
        simp only [sub_apply, add_apply, smul_apply, hsign, neg_zsmul, neg_apply]
        abel_nf
      rw [hcur_d, map_sub]
      abel
    have hremB (w : Fin (m + 2) → V) :
        ((toIndB rep (m + 2)).symm ⁅(⟨u⟩ : InducedLie T),
            toIndB rep (m + 2) (hB T (m + 1) fB)⁆) w -
          ((-1 : ℤ) ^ (m + 2) •
            compT T (m + 2) ((toRepB rep (m + 2)).symm ⁅T u, toRepB rep (m + 2) fB⁆)) w =
          -((-1 : ℤ) ^ (m + 2) • S (rep.mu u (fB (T ∘ w)))) := by
      rw [toIndB_symm_lie_toIndB, smul_apply, compT]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, compLinearMap_apply, toRepB_symm_lie_toRepB,
        hB_apply, show m + 1 + 1 = m + 2 from rfl, zsmul_sub, Finset.smul_sum]
      have hsum : (∑ j : Fin (m + 2), (-1 : ℤ) ^ (m + 2) •
            fB (T ∘ Function.update w j (⁅T u, w j⁆ - ⁅T (w j), u⁆))) =
          ∑ j : Fin (m + 2), (-1 : ℤ) ^ (m + 2) •
            fB (Function.update (T ∘ w) j ⁅T u, T (w j)⁆) := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ (m + 2) • fB ·)
          (funext fun l ↦ ?_)
        rcases eq_or_ne l j with rfl | hlj
        · simp [hT_op.map_lie_relRotaBaxter]
        · simp [Function.update_of_ne hlj]
      rw [hsum]
      simp only [Function.comp_def, map_zsmul]
      abel
    simp_rw [curryLeft_add, LinearMap.add_apply]
    rw [hcur_p, hcur_b, hcur_m]
    ext w
    have hih_w := congrArg (fun η ↦ η w) hih
    have hstep := partial_sEval_add_hM_deltaM_step rep m fB fM u w
    have hremB_w := hremB w
    simp only [add_apply, sub_apply, zero_apply] at hih_w ⊢
    calc (((toIndB rep (m + 2)).symm ⁅(⟨u⟩ : InducedLie T),
            toIndB rep (m + 2) (hB T (m + 1) fB)⁆) w +
          ((toIndB rep (m + 2)).symm ⁅(⟨u⟩ : InducedLie T),
            toIndB rep (m + 2) (hM T S (m + 1) fM)⁆) w -
          (partialOp rep (m + 1) (sEval T S (m + 1) fM u) w -
            partialOp rep (m + 1) (hB T m (fB.curryLeft (T u)) +
              hM T S m (fM.curryLeft (T u))) w) +
          ((-((-1 : ℤ) ^ (m + 2)) •
            compT T (m + 2) ((toRepB rep (m + 2)).symm ⁅T u, toRepB rep (m + 2) fB⁆)) w +
            hB T (m + 1) (deltaB rep m (fB.curryLeft (T u))) w)) +
          (sEval T S (m + 2) (deltaM rep (m + 1) (fB, fM)) u w -
            hM T S (m + 1) ((toHomMod rep (m + 1)).symm ⁅T u, toHomMod rep (m + 1) fM⁆) w +
            hM T S (m + 1) (deltaM rep m (fB.curryLeft (T u), fM.curryLeft (T u))) w)
        = (partialOp rep (m + 1) (hB T m (fB.curryLeft (T u)) + hM T S m (fM.curryLeft (T u))) w +
            hB T (m + 1) (deltaB rep m (fB.curryLeft (T u))) w +
            hM T S (m + 1) (deltaM rep m (fB.curryLeft (T u), fM.curryLeft (T u))) w) +
          ((((toIndB rep (m + 2)).symm ⁅(⟨u⟩ : InducedLie T),
              toIndB rep (m + 2) (hB T (m + 1) fB)⁆) w -
            ((-1 : ℤ) ^ (m + 2) •
              compT T (m + 2) ((toRepB rep (m + 2)).symm ⁅T u, toRepB rep (m + 2) fB⁆)) w) +
          ((((toIndB rep (m + 2)).symm ⁅(⟨u⟩ : InducedLie T),
              toIndB rep (m + 2) (hM T S (m + 1) fM)⁆) w -
            partialOp rep (m + 1) (sEval T S (m + 1) fM u) w) +
            (sEval T S (m + 2) (deltaM rep (m + 1) (fB, fM)) u w -
              hM T S (m + 1) ((toHomMod rep (m + 1)).symm ⁅T u, toHomMod rep (m + 1) fM⁆) w))) := by
            simp only [neg_zsmul, neg_apply]; abel
      _ = 0 + (-((-1 : ℤ) ^ (m + 2) • S (rep.mu u (fB (T ∘ w)))) +
            (-1 : ℤ) ^ (m + 2) • S (rep.mu u (fB (T ∘ w)))) := by
            rw [hih_w, hremB_w, hstep]
      _ = 0 := by abel

/-- The relative Rota–Baxter coboundary operator squares to zero in every degree. -/
@[simp]
theorem d_d [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (n : ℕ)
    (c : Cochain R A V B M n) : d rep (n + 1) (d rep n c) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      have hc : hT T S 0 c = hB T 0 c.1 + hM T S 0 c.2 := rfl
      have hdm0 : deltaM rep 0 c = deltaM rep 0 (c.1, c.2) := rfl
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact deltaB_comp_deltaB rep 0 c.1
      · exact deltaM_deltaB_deltaM rep 0 c.1 c.2
      · change partialOp rep 1 (hT T S 0 c) + hT T S 1 (deltaB rep 0 c.1, deltaM rep 0 c) = 0
        rw [hc, hT_apply, hdm0, ← add_assoc]
        exact partial_hT_add_hT_delta rep 0 c.1 c.2
    | succ k =>
      have hpp : partialOp rep (k + 2) (partialOp rep (k + 1) c.2) = 0 :=
        partialOp_comp_partialOp rep (k + 1) c.2
      have hc : hT T S (k + 1) c.1 = hB T (k + 1) c.1.1 + hM T S (k + 1) c.1.2 := rfl
      have hdm1 : deltaM rep (k + 1) c.1 = deltaM rep (k + 1) (c.1.1, c.1.2) := rfl
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact deltaB_comp_deltaB rep (k + 1) c.1.1
      · exact deltaM_deltaB_deltaM rep (k + 1) c.1.1 c.1.2
      · change partialOp rep (k + 2) (partialOp rep (k + 1) c.2 + hT T S (k + 1) c.1) +
            hT T S (k + 2) (deltaB rep (k + 1) c.1.1, deltaM rep (k + 1) c.1) = 0
        rw [map_add (partialOp rep (k + 2)), hpp, zero_add, hc, hT_apply, hdm1, ← add_assoc]
        exact partial_hT_add_hT_delta rep (k + 1) c.1.1 c.1.2

/-- The relative Rota–Baxter coboundary operators compose to zero. -/
theorem d_comp_d [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (n : ℕ) :
    (d rep (n + 1)).comp (d rep n) = 0 :=
  LinearMap.ext (d_d rep n)

/-- The cochain complex `(𝒞*(𝒜, ℬ), 𝒟_R)` in `ModuleCat R`. -/
@[expose] noncomputable def cochainComplex [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (Cochain R A V B M n))
    (fun n ↦ ModuleCat.ofHom (d rep n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, d_comp_d, ModuleCat.ofHom_zero]

/-- The `n`-th cohomology of `(A, V, T)` with coefficients in `rep`. -/
noncomputable abbrev cohomology [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) (n : ℕ) :
    ModuleCat R :=
  (cochainComplex rep).homology n

end Complex

end LieAlgebra.RelRotaBaxter.Cohomology
