module

public import PaperLib.Optimization.Control.SystemLag

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Willems' Fundamental Lemma, Behavioral Rank Identifiability, and Partitioned Prediction

This module builds on `PaperLib.Optimization.Control.SystemLag` to establish the
finite-horizon algebraic theory of data-driven LTI system representation and partitioned
past/future trajectory prediction over arbitrary fields:

1. **Input–output Hankel matrices, `Sum.elim` equivalence, and shift-invariance**:
   `PaperLib.Matrix.ioHankelMatrix`, `PaperLib.Matrix.signalSumStackEquiv`,
   `PaperLib.Matrix.ioHankelSpan`, and the shift-invariance inclusions
   `PaperLib.Matrix.ioHankelSpan_le_ltiBehavior` and
   `PaperLib.Matrix.range_hankelMatrix_le_autonomousBehavior`.
2. **Behavior dimensions and Markovsky–Dörfler finite-horizon rank identifiability**:
   `PaperLib.Matrix.finrank_autonomousBehavior_of_systemLag_le`,
   `PaperLib.Matrix.finrank_ltiBehavior_of_systemLag_le`,
   `PaperLib.Matrix.markovsky_dorfler_autonomous_iff`,
   `PaperLib.Matrix.markovsky_dorfler_io_iff`, and
   `PaperLib.Matrix.markovsky_dorfler_sumElim_iff`.
3. **Willems' Fundamental Lemma**: `PaperLib.Matrix.stateInputMatrix`, surjectivity and full row
   rank `PaperLib.Matrix.surjective_stateInputMatrix_of_isControllable` via Cayley–Hamilton,
   `PaperLib.Matrix.willems_fundamental_lemma_of_isControllable`, and the general behavioral version
   `PaperLib.Matrix.willems_fundamental_lemma` (and
   `PaperLib.Matrix.willems_fundamental_lemma_sumElim`), deduced via
   `PaperLib.Matrix.exists_observable_realization_same_ltiBehavior`.
4. **Partitioned past/future trajectory representation and unique output continuation**:
   `PaperLib.Matrix.exists_g_past_future_iff_mem_ltiBehavior` and
   `PaperLib.Matrix.hankelFuture_mulVec_eq_of_systemLag_le`.
5. **Concrete `ℚ` positive and hypothesis-sharpness witnesses**: controllable `Fin 2` Willems
   witness, failure without behavioral controllability, and failure at excitation order
   `t + n - 1`.

## Main declarations

- `PaperLib.Matrix.ioHankelMatrix`, `PaperLib.Matrix.signalSumStackEquiv`,
  `PaperLib.Matrix.rank_hankelMatrix_sumElim_eq_rank_ioHankelMatrix`,
  `PaperLib.Matrix.ioHankelSpan`, `PaperLib.Matrix.ioHankelSpan_le_ltiBehavior`,
  `PaperLib.Matrix.range_hankelMatrix_le_autonomousBehavior`.
- `PaperLib.Matrix.finrank_autonomousBehavior_of_systemLag_le`,
  `PaperLib.Matrix.finrank_ltiBehavior_of_systemLag_le`,
  `PaperLib.Matrix.markovsky_dorfler_autonomous_iff`,
  `PaperLib.Matrix.markovsky_dorfler_io_iff`, `PaperLib.Matrix.markovsky_dorfler_sumElim_iff`.
- `PaperLib.Matrix.stateInputMatrix`,
  `PaperLib.Matrix.surjective_stateInputMatrix_of_isControllable`,
  `PaperLib.Matrix.rank_stateInputMatrix_of_isControllable`,
  `PaperLib.Matrix.willems_fundamental_lemma_of_isControllable`,
  `PaperLib.Matrix.willems_fundamental_lemma`,
  `PaperLib.Matrix.willems_fundamental_lemma_sumElim`.
- `PaperLib.Matrix.exists_g_past_future_iff_mem_ltiBehavior`,
  `PaperLib.Matrix.hankelFuture_mulVec_eq_of_systemLag_le`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Input–output Hankel matrix, Sum.elim equivalence, and shift-invariance -/

section IOHankel

/-- Joint input–output block Hankel matrix `[H_L(u); H_L(y)]` stacked by `Matrix.fromRows`. -/
def ioHankelMatrix (L : ℕ) {T : ℕ} {m p R : Type*} (hL : L ≤ T)
    (u : Fin T → m → R) (y : Fin T → p → R) :
    _root_.Matrix ((Fin L × m) ⊕ (Fin L × p)) (Fin (T - L + 1)) R :=
  _root_.Matrix.fromRows (hankelMatrix L hL u) (hankelMatrix L hL y)

/-- Definitional unfolding of `PaperLib.Matrix.ioHankelMatrix`. -/
theorem ioHankelMatrix_def (L : ℕ) {T : ℕ} {m p R : Type*} (hL : L ≤ T)
    (u : Fin T → m → R) (y : Fin T → p → R) :
    ioHankelMatrix L hL u y =
      _root_.Matrix.fromRows (hankelMatrix L hL u) (hankelMatrix L hL y) := by
  rfl

/-- Upper input-block evaluation of `PaperLib.Matrix.ioHankelMatrix`. -/
@[simp]
theorem ioHankelMatrix_apply_inl (L : ℕ) {T : ℕ} {m p R : Type*} (hL : L ≤ T)
    (u : Fin T → m → R) (y : Fin T → p → R) (q : Fin L × m) (j : Fin (T - L + 1)) :
    ioHankelMatrix L hL u y (Sum.inl q) j = hankelMatrix L hL u q j := by
  rfl

/-- Lower output-block evaluation of `PaperLib.Matrix.ioHankelMatrix`. -/
@[simp]
theorem ioHankelMatrix_apply_inr (L : ℕ) {T : ℕ} {m p R : Type*} (hL : L ≤ T)
    (u : Fin T → m → R) (y : Fin T → p → R) (q : Fin L × p) (j : Fin (T - L + 1)) :
    ioHankelMatrix L hL u y (Sum.inr q) j = hankelMatrix L hL y q j := by
  rfl

/-- `R`-linear equivalence separating a stacked joint `m ⊕ p`-valued signal into input and output
stacked trajectories. -/
def signalSumStackEquiv (R : Type*) [Semiring R] (L : ℕ) (m p : Type*) :
    ((Fin L × (m ⊕ p)) → R) ≃ₗ[R] (((Fin L × m) → R) × ((Fin L × p) → R)) where
  toFun w := (fun q ↦ w (q.1, Sum.inl q.2), fun q ↦ w (q.1, Sum.inr q.2))
  invFun z q := Sum.elim (fun a ↦ z.1 (q.1, a)) (fun b ↦ z.2 (q.1, b)) q.2
  left_inv w := by ext ⟨k, a | b⟩ <;> rfl
  right_inv z := by ext ⟨k, a⟩ <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward application of `PaperLib.Matrix.signalSumStackEquiv`. -/
@[simp]
theorem signalSumStackEquiv_apply (R : Type*) [Semiring R] (L : ℕ) (m p : Type*)
    (w : (Fin L × (m ⊕ p)) → R) :
    signalSumStackEquiv R L m p w =
      (fun q ↦ w (q.1, Sum.inl q.2), fun q ↦ w (q.1, Sum.inr q.2)) := by
  rfl

/-- Inverse application of `PaperLib.Matrix.signalSumStackEquiv`. -/
@[simp]
theorem signalSumStackEquiv_symm_apply (R : Type*) [Semiring R] (L : ℕ) (m p : Type*)
    (z : ((Fin L × m) → R) × ((Fin L × p) → R)) (q : Fin L × (m ⊕ p)) :
    (signalSumStackEquiv R L m p).symm z q =
      Sum.elim (fun a ↦ z.1 (q.1, a)) (fun b ↦ z.2 (q.1, b)) q.2 := by
  rfl

/-- Multiplying the Hankel matrix of `k ↦ Sum.elim (u k) (y k)` by `g` agrees under
`PaperLib.Matrix.signalSumStackEquiv` with `(hankelMatrix L hL u *ᵥ g, hankelMatrix L hL y *ᵥ g)`.
-/
theorem signalSumStackEquiv_hankelMatrix_sumElim_mulVec {R m p : Type*} [CommSemiring R]
    {L T : ℕ} (hL : L ≤ T) (u : Fin T → m → R) (y : Fin T → p → R)
    (g : Fin (T - L + 1) → R) :
    signalSumStackEquiv R L m p (hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k)) *ᵥ g) =
      (hankelMatrix L hL u *ᵥ g, hankelMatrix L hL y *ᵥ g) := by
  ext ⟨i, a⟩ <;> simp [_root_.Matrix.mulVec, dotProduct]

private def prodSumEquiv (L : ℕ) (m p : Type*) :
    (Fin L × (m ⊕ p)) ≃ ((Fin L × m) ⊕ (Fin L × p)) where
  toFun q := Sum.elim (fun a ↦ Sum.inl (q.1, a)) (fun b ↦ Sum.inr (q.1, b)) q.2
  invFun := Sum.elim (fun q ↦ (q.1, Sum.inl q.2)) (fun q ↦ (q.1, Sum.inr q.2))
  left_inv q := by rcases q with ⟨k, a | b⟩ <;> rfl
  right_inv q := by rcases q with ⟨k, a⟩ | ⟨k, b⟩ <;> rfl

/-- Over any field, the rank of the `Sum.elim` Hankel matrix equals the rank of
`PaperLib.Matrix.ioHankelMatrix`. -/
theorem rank_hankelMatrix_sumElim_eq_rank_ioHankelMatrix {K m p : Type*} [Field K]
    {L T : ℕ} (hL : L ≤ T) (u : Fin T → m → K) (y : Fin T → p → K) :
    (hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k))).rank =
      (ioHankelMatrix L hL u y).rank := by
  let e := prodSumEquiv L m p
  have hsub : hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k)) =
      (ioHankelMatrix L hL u y).submatrix e id := by
    ext ⟨k, a | b⟩ j <;> simp [e, prodSumEquiv]
  let L_eq : (((Fin L × m) ⊕ (Fin L × p)) → K) ≃ₗ[K] ((Fin L × (m ⊕ p)) → K) :=
    LinearEquiv.funCongrLeft K K e
  have hmap :
      LinearMap.range (hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k))).mulVecLin =
        Submodule.map L_eq.toLinearMap (LinearMap.range (ioHankelMatrix L hL u y).mulVecLin) := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map, mulVecLin_apply, LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨ioHankelMatrix L hL u y *ᵥ g, ⟨g, rfl⟩, ?_⟩,
      fun ⟨_, ⟨g, rfl⟩, hg⟩ ↦ ⟨g, ?_⟩⟩
    · rw [← hg, hsub]; ext q; rfl
    · rw [← hg, hsub]; ext q; rfl
  rw [← _root_.Matrix.finrank_range_mulVecLin, hmap, L_eq.finrank_map_eq,
    _root_.Matrix.finrank_range_mulVecLin]

/-- Column span of the joint input–output Hankel data `(hankelMatrix L hL u, hankelMatrix L hL y)`
inside `((Fin L × m) → R) × ((Fin L × p) → R)`. -/
def ioHankelSpan (L : ℕ) {T : ℕ} {m p R : Type*} [CommSemiring R] (hL : L ≤ T)
    (u : Fin T → m → R) (y : Fin T → p → R) :
    Submodule R (((Fin L × m) → R) × ((Fin L × p) → R)) :=
  LinearMap.range ((hankelMatrix L hL u).mulVecLin.prod (hankelMatrix L hL y).mulVecLin)

/-- Definitional unfolding of `PaperLib.Matrix.ioHankelSpan`. -/
theorem ioHankelSpan_def (L : ℕ) {T : ℕ} {m p R : Type*} [CommSemiring R] (hL : L ≤ T)
    (u : Fin T → m → R) (y : Fin T → p → R) :
    ioHankelSpan L hL u y =
      LinearMap.range ((hankelMatrix L hL u).mulVecLin.prod (hankelMatrix L hL y).mulVecLin) := by
  rfl

/-- Membership characterization of `PaperLib.Matrix.ioHankelSpan`. -/
theorem mem_ioHankelSpan_iff {L T : ℕ} {m p R : Type*} [CommSemiring R] (hL : L ≤ T)
    (u : Fin T → m → R) (y : Fin T → p → R)
    {u_s : (Fin L × m) → R} {y_s : (Fin L × p) → R} :
    (u_s, y_s) ∈ ioHankelSpan L hL u y ↔
      ∃ g : Fin (T - L + 1) → R,
        hankelMatrix L hL u *ᵥ g = u_s ∧ hankelMatrix L hL y *ᵥ g = y_s := by
  rw [ioHankelSpan_def, LinearMap.mem_range]
  constructor
  · rintro ⟨g, hg⟩; exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
  · rintro ⟨g, hgu, hgy⟩; exact ⟨g, Prod.ext hgu hgy⟩

/-- Image of the `Sum.elim` Hankel range under `PaperLib.Matrix.signalSumStackEquiv` equals
`PaperLib.Matrix.ioHankelSpan`. -/
theorem map_signalSumStackEquiv_range_hankelMatrix_sumElim {R m p : Type*} [CommSemiring R]
    {L T : ℕ} (hL : L ≤ T) (u : Fin T → m → R) (y : Fin T → p → R) :
    Submodule.map (signalSumStackEquiv R L m p).toLinearMap
        (LinearMap.range (hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k))).mulVecLin) =
      ioHankelSpan L hL u y := by
  ext ⟨u_s, y_s⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply, LinearEquiv.coe_toLinearMap,
    mem_ioHankelSpan_iff]
  constructor
  · rintro ⟨w, ⟨g, rfl⟩, hw⟩
    rw [signalSumStackEquiv_hankelMatrix_sumElim_mulVec] at hw
    exact ⟨g, congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  · rintro ⟨g, hgu, hgy⟩
    refine ⟨hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k)) *ᵥ g, ⟨g, rfl⟩, ?_⟩
    rw [signalSumStackEquiv_hankelMatrix_sumElim_mulVec, hgu, hgy]

/-- Over a field, `Module.finrank K (ioHankelSpan L hL u y)` equals
`(ioHankelMatrix L hL u y).rank`. -/
theorem finrank_ioHankelSpan {K m p : Type*} [Field K] {L T : ℕ} (hL : L ≤ T)
    (u : Fin T → m → K) (y : Fin T → p → K) :
    Module.finrank K (ioHankelSpan L hL u y) = (ioHankelMatrix L hL u y).rank := by
  let e : (((Fin L × m) ⊕ (Fin L × p)) → K) ≃ₗ[K] (((Fin L × m) → K) × ((Fin L × p) → K)) :=
    { toFun := fun f ↦ (fun q ↦ f (Sum.inl q), fun q ↦ f (Sum.inr q))
      invFun := fun z ↦ Sum.elim z.1 z.2
      left_inv := fun f ↦ by ext (q | q) <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap :
      ioHankelSpan L hL u y =
        Submodule.map e.toLinearMap (LinearMap.range (ioHankelMatrix L hL u y).mulVecLin) := by
    ext ⟨u_s, y_s⟩
    simp only [mem_ioHankelSpan_iff, Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨g, hgu, hgy⟩
      refine ⟨ioHankelMatrix L hL u y *ᵥ g, ⟨g, rfl⟩, Prod.ext ?_ ?_⟩
      · rw [← hgu]; ext q; rfl
      · rw [← hgy]; ext q; rfl
    · rintro ⟨_, ⟨g, rfl⟩, h⟩
      exact ⟨g, (congrArg Prod.fst h), (congrArg Prod.snd h)⟩
  rw [hmap, e.finrank_map_eq, _root_.Matrix.finrank_range_mulVecLin]

/-- Shift-invariance of finite-horizon LTI behavior: any trajectory in `ltiBehavior A B C D T`
generates an order-`L` Hankel span contained in `ltiBehavior A B C D L` for `L ≤ T`. -/
theorem ioHankelSpan_le_ltiBehavior {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] {A : _root_.Matrix n n R} {B : _root_.Matrix n m R} {C : _root_.Matrix p n R}
    {D : _root_.Matrix p m R} {L T : ℕ} {u : Fin T → m → R} {y : Fin T → p → R}
    (hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D T) (hL : L ≤ T) :
    ioHankelSpan L hL u y ≤ ltiBehavior A B C D L := by
  obtain ⟨x₀, hx₀⟩ := stackTraj_mem_ltiBehavior_iff.mp hmem
  let u_ext : ℕ → m → R := fun t ↦ if ht : t < T then u ⟨t, ht⟩ else 0
  have hcol : ∀ j : Fin (T - L + 1),
      ((hankelMatrix L hL u).col j, (hankelMatrix L hL y).col j) ∈ ltiBehavior A B C D L := by
    intro j
    have hu : (hankelMatrix L hL u).col j = stackTraj (fun i : Fin L ↦ u_ext ((j : ℕ) + i)) := by
      rw [hankelMatrix_col, stackTraj_eq_iff]
      ext i a
      simp [u_ext, show (j : ℕ) + (i : ℕ) < T by omega, Nat.add_comm]
    have hy : (hankelMatrix L hL y).col j =
        stackTraj (fun i : Fin L ↦
          ltiOutput A B C D (controlTrajectory A B x₀ u_ext j)
            (fun t ↦ u_ext ((j : ℕ) + t)) i) := by
      rw [hankelMatrix_col, stackTraj_eq_iff]
      ext i a
      have hlt : (i : ℕ) + (j : ℕ) < T := by omega
      have h1 := hx₀ ⟨(i : ℕ) + (j : ℕ), hlt⟩
      simp only at h1
      rw [h1, show (i : ℕ) + (j : ℕ) = (j : ℕ) + (i : ℕ) by omega, ltiOutput_add_time]
    rw [hu, hy]
    exact ltiOutput_mem_ltiBehavior A B C D L (controlTrajectory A B x₀ u_ext j)
      (fun t ↦ u_ext ((j : ℕ) + t))
  rintro ⟨u_s, y_s⟩ hsp
  obtain ⟨g, rfl, rfl⟩ := (mem_ioHankelSpan_iff hL u y).mp hsp
  have hsum : (hankelMatrix L hL u *ᵥ g, hankelMatrix L hL y *ᵥ g) =
      ∑ j : Fin (T - L + 1), g j • ((hankelMatrix L hL u).col j, (hankelMatrix L hL y).col j) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    constructor <;> ext ⟨k, a⟩ <;> simp [_root_.Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (g j) (hcol j)

/-- Shift-invariance of autonomous behavior: any trajectory in `autonomousBehavior A C T`
generates an order-`L` Hankel range contained in `autonomousBehavior A C L` for `L ≤ T`. -/
theorem range_hankelMatrix_le_autonomousBehavior {R n p : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {A : _root_.Matrix n n R} {C : _root_.Matrix p n R} {L T : ℕ}
    {d : Fin T → p → R} (hmem : stackTraj d ∈ autonomousBehavior A C T) (hL : L ≤ T) :
    LinearMap.range (hankelMatrix L hL d).mulVecLin ≤ autonomousBehavior A C L := by
  obtain ⟨x₀, hx₀⟩ := mem_autonomousBehavior_iff.mp hmem
  rintro _ ⟨g, rfl⟩
  rw [mulVecLin_apply, mem_autonomousBehavior_iff]
  refine ⟨∑ j : Fin (T - L + 1), g j • ((A ^ (j : ℕ)) *ᵥ x₀), ?_⟩
  ext ⟨i, a⟩
  rw [observabilityMatrixUpTo_mulVec_apply, ← mulVecLin_apply, map_sum, Finset.sum_apply,
    _root_.Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : (i : ℕ) + (j : ℕ) < T := by omega
  have hrow := congrFun hx₀ (⟨(i : ℕ) + (j : ℕ), hij⟩, a)
  rw [observabilityMatrixUpTo_mulVec_apply, stackTraj_apply] at hrow
  rw [hankelMatrix_apply, ← hrow, map_smul, mulVecLin_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm, mulVec_mulVec, _root_.Matrix.mul_assoc, ← pow_add]

end IOHankel

/-! ### Behavior dimensions and Markovsky–Dörfler finite-horizon rank identifiability -/

section RankIdentifiability

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype p]

/-- For any horizon `L ≥ systemLag A C`, `autonomousBehavior A C L` has dimension
`minimalOrder A C`. -/
theorem finrank_autonomousBehavior_of_systemLag_le {A : _root_.Matrix n n K}
    {C : _root_.Matrix p n K} {L : ℕ} (hlag : systemLag A C ≤ L) :
    Module.finrank K (autonomousBehavior A C L) = minimalOrder A C := by
  rw [autonomousBehavior_def, _root_.Matrix.finrank_range_mulVecLin,
    (rank_observabilityMatrixUpTo_eq_minimalOrder_iff A C L).mpr hlag]

omit [Fintype p] in
private lemma finrank_ltiBehavior_eq [Fintype m] (A : _root_.Matrix n n K)
    (B : _root_.Matrix n m K) (C : _root_.Matrix p n K) (D : _root_.Matrix p m K) (L : ℕ) :
    Module.finrank K (ltiBehavior A B C D L) =
      L * Fintype.card m + (observabilityMatrixUpTo A C L).rank := by
  have : Module.Finite K (ltiBehavior A B C D L) :=
    ltiBehavior_def A B C D L ▸ Module.Finite.range _
  let π := (LinearMap.fst K ((Fin L × m) → K) ((Fin L × p) → K)).domRestrict (ltiBehavior A B C D L)
  have hrange : LinearMap.range π = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u_s
    refine ⟨⟨(u_s, impulseToeplitz A B C D L *ᵥ u_s),
      mem_ltiBehavior_iff.mpr ⟨0, by simp⟩⟩, rfl⟩
  let eKer : LinearMap.ker π ≃ₗ[K] autonomousBehavior A C L :=
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨w.val.2, (zero_pair_mem_ltiBehavior_iff_mem_autonomousBehavior A B C D L w.val.2).mp
          (by
            have hfst : w.val.1 = 0 := by simpa [π] using hw
            have hmem : (w.val.1, w.val.2) ∈ ltiBehavior A B C D L := w.property
            rwa [hfst] at hmem)⟩
      invFun := fun ⟨y_s, hy⟩ ↦
        ⟨⟨(0, y_s), (zero_pair_mem_ltiBehavior_iff_mem_autonomousBehavior A B C D L y_s).mpr hy⟩,
          rfl⟩
      left_inv := fun ⟨⟨⟨u_s, y_s⟩, _⟩, hw⟩ ↦ by
        have hfst : u_s = 0 := by simpa [π] using hw
        subst hfst; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsum := π.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    eKer.finrank_eq, autonomousBehavior_def, _root_.Matrix.finrank_range_mulVecLin] at hsum
  exact hsum.symm

/-- For any horizon `L ≥ systemLag A C`, `ltiBehavior A B C D L` has dimension
`L * Fintype.card m + minimalOrder A C`. -/
theorem finrank_ltiBehavior_of_systemLag_le [Fintype m] {A : _root_.Matrix n n K}
    {B : _root_.Matrix n m K} {C : _root_.Matrix p n K} {D : _root_.Matrix p m K} {L : ℕ}
    (hlag : systemLag A C ≤ L) :
    Module.finrank K (ltiBehavior A B C D L) = L * Fintype.card m + minimalOrder A C := by
  rw [finrank_ltiBehavior_eq, (rank_observabilityMatrixUpTo_eq_minimalOrder_iff A C L).mpr hlag]

/-- **Markovsky–Dörfler autonomous rank identifiability.** If `stackTraj d ∈ autonomousBehavior A C
T`, `L ≤ T`, and `systemLag A C ≤ L`, then `range (hankelMatrix L hL d) = autonomousBehavior A C L`
iff `(hankelMatrix L hL d).rank = minimalOrder A C`. -/
theorem markovsky_dorfler_autonomous_iff {A : _root_.Matrix n n K} {C : _root_.Matrix p n K}
    {L T : ℕ} {d : Fin T → p → K} (hmem : stackTraj d ∈ autonomousBehavior A C T) (hL : L ≤ T)
    (hlag : systemLag A C ≤ L) :
    LinearMap.range (hankelMatrix L hL d).mulVecLin = autonomousBehavior A C L ↔
      (hankelMatrix L hL d).rank = minimalOrder A C := by
  have hle := range_hankelMatrix_le_autonomousBehavior hmem hL
  have hfin := finrank_autonomousBehavior_of_systemLag_le hlag
  constructor
  · intro heq; rw [← _root_.Matrix.finrank_range_mulVecLin, heq, hfin]
  · intro hrank
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [_root_.Matrix.finrank_range_mulVecLin, hrank, hfin]

/-- **Markovsky–Dörfler input–output rank identifiability.** If `(stackTraj u, stackTraj y) ∈
ltiBehavior A B C D T`, `L ≤ T`, and `systemLag A C ≤ L`, then `ioHankelSpan L hL u y =
ltiBehavior A B C D L` iff `(ioHankelMatrix L hL u y).rank = L * Fintype.card m + minimalOrder A C`.
-/
theorem markovsky_dorfler_io_iff [Fintype m] {A : _root_.Matrix n n K} {B : _root_.Matrix n m K}
    {C : _root_.Matrix p n K} {D : _root_.Matrix p m K} {L T : ℕ} {u : Fin T → m → K}
    {y : Fin T → p → K} (hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D T) (hL : L ≤ T)
    (hlag : systemLag A C ≤ L) :
    ioHankelSpan L hL u y = ltiBehavior A B C D L ↔
      (ioHankelMatrix L hL u y).rank = L * Fintype.card m + minimalOrder A C := by
  have hle := ioHankelSpan_le_ltiBehavior hmem hL
  have hfin := finrank_ltiBehavior_of_systemLag_le (A := A) (B := B) (C := C) (D := D) hlag
  constructor
  · intro heq; rw [← finrank_ioHankelSpan, heq, hfin]
  · intro hrank
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_ioHankelSpan, hrank, hfin]

/-- **Markovsky–Dörfler `Sum.elim` rank identifiability** in terms of
`hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k))`. -/
theorem markovsky_dorfler_sumElim_iff [Fintype m] {A : _root_.Matrix n n K}
    {B : _root_.Matrix n m K} {C : _root_.Matrix p n K} {D : _root_.Matrix p m K} {L T : ℕ}
    {u : Fin T → m → K} {y : Fin T → p → K}
    (hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D T) (hL : L ≤ T)
    (hlag : systemLag A C ≤ L) :
    Submodule.map (signalSumStackEquiv K L m p).toLinearMap
        (LinearMap.range (hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k))).mulVecLin) =
      ltiBehavior A B C D L ↔
      (hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k))).rank =
        L * Fintype.card m + minimalOrder A C := by
  rw [map_signalSumStackEquiv_range_hankelMatrix_sumElim,
    rank_hankelMatrix_sumElim_eq_rank_ioHankelMatrix]
  exact markovsky_dorfler_io_iff hmem hL hlag

end RankIdentifiability

/-! ### Willems' Fundamental Lemma -/

section WillemsFundamentalLemma

/-- Stacked state–input matrix `[x(0), …, x(T - t); H_t(u)]` of an input–state rollout. -/
def stateInputMatrix (t : ℕ) {T : ℕ} (ht : t ≤ T) {K n m : Type*} [CommRing K]
    [Fintype n] [Fintype m] (A : _root_.Matrix n n K) (B : _root_.Matrix n m K)
    (x₀ : n → K) (u : Fin T → m → K) :
    _root_.Matrix (n ⊕ (Fin t × m)) (Fin (T - t + 1)) K :=
  _root_.Matrix.fromRows
    (_root_.Matrix.of fun i (j : Fin (T - t + 1)) ↦
      controlTrajectory A B x₀ (fun k ↦ if hk : k < T then u ⟨k, hk⟩ else 0) j i)
    (hankelMatrix t ht u)

/-- Definitional unfolding of `PaperLib.Matrix.stateInputMatrix`. -/
theorem stateInputMatrix_def (t : ℕ) {T : ℕ} (ht : t ≤ T) {K n m : Type*} [CommRing K]
    [Fintype n] [Fintype m] (A : _root_.Matrix n n K) (B : _root_.Matrix n m K)
    (x₀ : n → K) (u : Fin T → m → K) :
    stateInputMatrix t ht A B x₀ u =
      _root_.Matrix.fromRows
        (_root_.Matrix.of fun i (j : Fin (T - t + 1)) ↦
          controlTrajectory A B x₀ (fun k ↦ if hk : k < T then u ⟨k, hk⟩ else 0) j i)
        (hankelMatrix t ht u) := by
  rfl

/-- Upper state-row evaluation of `PaperLib.Matrix.stateInputMatrix`. -/
@[simp]
theorem stateInputMatrix_apply_inl (t : ℕ) {T : ℕ} (ht : t ≤ T) {K n m : Type*} [CommRing K]
    [Fintype n] [Fintype m] (A : _root_.Matrix n n K) (B : _root_.Matrix n m K)
    (x₀ : n → K) (u : Fin T → m → K) (i : n) (j : Fin (T - t + 1)) :
    stateInputMatrix t ht A B x₀ u (Sum.inl i) j =
      controlTrajectory A B x₀ (fun k ↦ if hk : k < T then u ⟨k, hk⟩ else 0) j i := by
  rfl

/-- Lower input-Hankel evaluation of `PaperLib.Matrix.stateInputMatrix`. -/
@[simp]
theorem stateInputMatrix_apply_inr (t : ℕ) {T : ℕ} (ht : t ≤ T) {K n m : Type*} [CommRing K]
    [Fintype n] [Fintype m] (A : _root_.Matrix n n K) (B : _root_.Matrix n m K)
    (x₀ : n → K) (u : Fin T → m → K) (q : Fin t × m) (j : Fin (T - t + 1)) :
    stateInputMatrix t ht A B x₀ u (Sum.inr q) j = hankelMatrix t ht u q j := by
  rfl

private lemma hankel_vecMul_zero_of_stateInput_vecMul_zero
    {K n m : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]
    {t T : ℕ} {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {x₀ : n → K}
    {u : Fin T → m → K} (hL : t + Fintype.card n ≤ T) {ξ : n → K} {η : (Fin t × m) → K}
    (hzero : Sum.elim ξ η ᵥ*
      stateInputMatrix t ((Nat.le_add_right t (Fintype.card n)).trans hL) A B x₀ u = 0) :
    let d := Fintype.card n
    let α : ℕ → (Fin (t + d) × m) → K := fun s l ↦
      if (l.1 : ℕ) < s then (ξ ᵥ* (A ^ (s - 1 - (l.1 : ℕ)) * B)) l.2 else 0
    let β : ℕ → (Fin (t + d) × m) → K := fun s l ↦
      if h : s ≤ (l.1 : ℕ) ∧ (l.1 : ℕ) - s < t then η (⟨(l.1 : ℕ) - s, h.2⟩, l.2) else 0
    (∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s • (α s + β s)) ᵥ*
      hankelMatrix (t + d) hL u = 0 := by
  intro d α β
  let ht := (Nat.le_add_right t d).trans hL
  let u_ext : ℕ → m → K := fun k ↦ if hk : k < T then u ⟨k, hk⟩ else 0
  let x : ℕ → n → K := controlTrajectory A B x₀ u_ext
  have hcol : ∀ j : Fin (T - t + 1),
      ξ ⬝ᵥ x j + ∑ k : Fin t, ∑ a : m, η (k, a) * u ⟨(k : ℕ) + (j : ℕ), by omega⟩ a = 0 := by
    intro j
    simpa [_root_.Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, x, u_ext]
      using congrFun hzero j
  have hch : ∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s • A ^ s = 0 := by
    have hev := _root_.Matrix.aeval_self_charpoly A
    rwa [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim] at hev
  ext j
  simp only [Pi.zero_apply, _root_.Matrix.vecMul, dotProduct]
  rw [Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_apply, Finset.sum_mul]]
  rw [Finset.sum_comm]
  have hstep : ∀ s ∈ Finset.range (d + 1),
      ∑ l : Fin (t + d) × m,
        (A.charpoly.coeff s • (α s + β s)) l * hankelMatrix (t + d) hL u l j =
      A.charpoly.coeff s *
        ((∑ r ∈ Finset.range s, ξ ⬝ᵥ ((A ^ (s - 1 - r) * B) *ᵥ u_ext ((j : ℕ) + r))) +
          ∑ k : Fin t, ∑ a : m, η (k, a) * u_ext ((j : ℕ) + s + (k : ℕ)) a) := by
    intro s hs
    have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
    congr 1
    · let e_r : Fin s ↪ Fin (t + d) := Fin.castLEEmb (by omega)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e_r))]
      · rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range
          (fun r : ℕ ↦ ξ ⬝ᵥ ((A ^ (s - 1 - r) * B) *ᵥ u_ext ((j : ℕ) + r))) s]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrs : (r : ℕ) < s := r.isLt
        have hrt : (j : ℕ) + (r : ℕ) < T := by omega
        calc
          ∑ a : m, α s (e_r r, a) * hankelMatrix (t + d) hL u (e_r r, a) j
              = ∑ a : m, (ξ ᵥ* (A ^ (s - 1 - (r : ℕ)) * B)) a *
                  u ⟨(j : ℕ) + (r : ℕ), hrt⟩ a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [α, e_r, hrs, Nat.add_comm]
          _ = (ξ ᵥ* (A ^ (s - 1 - (r : ℕ)) * B)) ⬝ᵥ u_ext ((j : ℕ) + (r : ℕ)) := by
            simp [dotProduct, u_ext, hrt]
          _ = ξ ⬝ᵥ ((A ^ (s - 1 - (r : ℕ)) * B) *ᵥ u_ext ((j : ℕ) + (r : ℕ))) :=
            (dotProduct_mulVec _ _ _).symm
      · intro l _ hlmem
        have hlge : ¬ (l : ℕ) < s := fun hlt ↦
          hlmem (Finset.mem_map.mpr ⟨⟨l, hlt⟩, Finset.mem_univ _, rfl⟩)
        exact Finset.sum_eq_zero fun a _ ↦ by simp [α, hlge]
    · let e_k : Fin t ↪ Fin (t + d) :=
        ⟨fun k ↦ ⟨s + (k : ℕ), by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hek : ∀ k : Fin t, (e_k k : ℕ) = s + (k : ℕ) := fun _ ↦ rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e_k))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hβ : β s (e_k k, a) = η (k, a) := by
          dsimp [β]
          split_ifs with hcond
          · congr 2; exact Fin.ext (by dsimp only; rw [hek k]; omega)
          · exfalso; apply hcond; rw [hek k]; exact ⟨Nat.le_add_right _ _, by omega⟩
        have hkT : (j : ℕ) + s + (k : ℕ) < T := by omega
        have hkT' : (e_k k : ℕ) + (j : ℕ) < T := by rw [hek k]; omega
        have hu_eq : u ⟨(e_k k : ℕ) + (j : ℕ), hkT'⟩ a = u_ext ((j : ℕ) + s + (k : ℕ)) a := by
          dsimp [u_ext]
          rw [dite_eq_left_of_eq_true (eq_true hkT)]
          congr 2; rw [hek k]; omega
        rw [hβ, hankelMatrix_apply, hu_eq]
      · intro l _ hlmem
        have hlnot : ¬ (s ≤ (l : ℕ) ∧ (l : ℕ) - s < t) := by
          rintro ⟨hl1, hl2⟩
          apply hlmem
          have hv : ((⟨(l : ℕ) - s, hl2⟩ : Fin t) : ℕ) = (l : ℕ) - s := rfl
          refine Finset.mem_map.mpr ⟨⟨(l : ℕ) - s, hl2⟩, Finset.mem_univ _, Fin.ext ?_⟩
          rw [hek, hv]; omega
        exact Finset.sum_eq_zero fun a _ ↦ by
          have hβ0 : β s (l, a) = 0 := by dsimp [β]; split_ifs; rfl
          rw [hβ0, zero_mul]
  rw [Finset.sum_congr rfl hstep]
  have hzero_sum :
      ∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s *
        (ξ ⬝ᵥ x ((j : ℕ) + s) +
          ∑ k : Fin t, ∑ a : m, η (k, a) * u_ext ((j : ℕ) + s + (k : ℕ)) a) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hj_lt : (j : ℕ) + s < T - t + 1 := by omega
      have hcol_s := hcol ⟨(j : ℕ) + s, hj_lt⟩
      have hx_eq : x ((j : ℕ) + s) = x ↑(⟨(j : ℕ) + s, hj_lt⟩ : Fin (T - t + 1)) := rfl
      have hu_eq :
          (∑ k : Fin t, ∑ a : m, η (k, a) * u_ext ((j : ℕ) + s + (k : ℕ)) a) =
            ∑ k : Fin t, ∑ a : m,
              η (k, a) * u ⟨(k : ℕ) + ↑(⟨(j : ℕ) + s, hj_lt⟩ : Fin (T - t + 1)), by omega⟩ a := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hkT : (j : ℕ) + s + (k : ℕ) < T := by omega
        have hkT' : (k : ℕ) + ↑(⟨(j : ℕ) + s, hj_lt⟩ : Fin (T - t + 1)) < T := by dsimp; omega
        have hue : u_ext ((j : ℕ) + s + (k : ℕ)) a =
            u ⟨(k : ℕ) + ↑(⟨(j : ℕ) + s, hj_lt⟩ : Fin (T - t + 1)), hkT'⟩ a := by
          dsimp [u_ext]
          rw [dite_eq_left_of_eq_true (eq_true hkT)]
          congr 2; omega
        rw [hue]
      rw [hx_eq, hu_eq, hcol_s, mul_zero]
  have hx_exp : ∀ s : ℕ,
      ξ ⬝ᵥ x ((j : ℕ) + s) =
        ξ ⬝ᵥ ((A ^ s) *ᵥ x j) +
          ∑ r ∈ Finset.range s, ξ ⬝ᵥ ((A ^ (s - 1 - r) * B) *ᵥ u_ext ((j : ℕ) + r)) := fun s ↦ by
    have htr : x ((j : ℕ) + s) =
        (A ^ s) *ᵥ x j + ∑ r ∈ Finset.range s, (A ^ (s - 1 - r) * B) *ᵥ u_ext ((j : ℕ) + r) := by
      dsimp [x]
      rw [controlTrajectory_add_time, controlTrajectory_eq_pow_add_sum]
    rw [htr, dotProduct_add, dotProduct_sum]
  have hcayley :
      ∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s * (ξ ⬝ᵥ ((A ^ s) *ᵥ x j)) = 0 := by
    have hmv : (∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s • A ^ s) *ᵥ x j = 0 := by
      rw [hch, zero_mulVec]
    have hdot := congrArg (dotProduct ξ) hmv
    rw [dotProduct_zero, sum_mulVec] at hdot
    simpa [dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul] using hdot
  have hre :
      ∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s *
        (ξ ⬝ᵥ x ((j : ℕ) + s) +
          ∑ k : Fin t, ∑ a : m, η (k, a) * u_ext ((j : ℕ) + s + (k : ℕ)) a) =
      (∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s * (ξ ⬝ᵥ ((A ^ s) *ᵥ x j))) +
        ∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s *
          ((∑ r ∈ Finset.range s, ξ ⬝ᵥ ((A ^ (s - 1 - r) * B) *ᵥ u_ext ((j : ℕ) + r))) +
            ∑ k : Fin t, ∑ a : m, η (k, a) * u_ext ((j : ℕ) + s + (k : ℕ)) a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hx_exp s]
    ring
  rw [← hzero_sum, hre, hcayley, zero_add]

/-- **Controllability-based surjectivity of the state–input matrix.** If `IsControllable A B`
and `u` is persistently exciting of order `t + Fintype.card n`, then `stateInputMatrix t ht A B x₀
u` has full row rank and surjective `mulVecLin`. -/
theorem surjective_stateInputMatrix_of_isControllable
    {K n m : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]
    {t T : ℕ} {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {x₀ : n → K}
    {u : Fin T → m → K} (hctrl : IsControllable A B)
    (hPE : IsPersistentlyExciting (t + Fintype.card n) u) :
    Function.Surjective
      (stateInputMatrix t ((Nat.le_add_right t (Fintype.card n)).trans hPE.le)
        A B x₀ u).mulVecLin := by
  let d := Fintype.card n
  let ht := (Nat.le_add_right t d).trans hPE.le
  let M := stateInputMatrix t ht A B x₀ u
  have hinj : Function.Injective M.vecMul := by
    rw [show M.vecMul = M.vecMulLinear from rfl, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let ξ : n → K := fun i ↦ v (Sum.inl i)
    let η : (Fin t × m) → K := fun q ↦ v (Sum.inr q)
    have hv_eq : v = Sum.elim ξ η := by ext (i | q) <;> rfl
    rw [hv_eq] at hv ⊢
    obtain ⟨hL, hinjH⟩ := (isPersistentlyExciting_iff_injective_vecMul (t + d) u).mp hPE
    let α : ℕ → (Fin (t + d) × m) → K := fun s l ↦
      if (l.1 : ℕ) < s then (ξ ᵥ* (A ^ (s - 1 - (l.1 : ℕ)) * B)) l.2 else 0
    let β : ℕ → (Fin (t + d) × m) → K := fun s l ↦
      if h : s ≤ (l.1 : ℕ) ∧ (l.1 : ℕ) - s < t then η (⟨(l.1 : ℕ) - s, h.2⟩, l.2) else 0
    let ζ := ∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s • (α s + β s)
    have hζ_mul : ζ ᵥ* hankelMatrix (t + d) hL u = 0 :=
      hankel_vecMul_zero_of_stateInput_vecMul_zero hL hv
    have hζ0 : ζ = 0 := hinjH (by simpa [_root_.Matrix.zero_vecMul] using hζ_mul)
    have hlead : A.charpoly.coeff d = 1 := by
      dsimp [d]; rw [← A.charpoly_natDegree_eq_dim]; exact A.charpoly_monic.leadingCoeff
    have hη_rev : ∀ r (hr : r < t), ∀ a : m, η (⟨t - 1 - r, by omega⟩, a) = 0 := fun r ↦ by
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr a
        let l : Fin (t + d) := ⟨d + (t - 1 - r), by omega⟩
        have hζl : (∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s • (α s + β s)) (l, a) = 0 :=
          congrFun hζ0 (l, a)
        rw [Finset.sum_apply] at hζl
        have hzero_other : ∀ s ∈ Finset.range (d + 1), s ≠ d →
            (A.charpoly.coeff s • (α s + β s)) (l, a) = 0 := by
          intro s hs hsne
          have hsd : s < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hsne
          have hα0 : α s (l, a) = 0 := by
            dsimp [α, l]
            split_ifs
            · exfalso; omega
            · rfl
          have hβ0 : β s (l, a) = 0 := by
            dsimp [β, l]
            split_ifs with h
            · have hr' : t - 1 - ((d + (t - 1 - r)) - s) < r := by omega
              have hη' := ih (t - 1 - ((d + (t - 1 - r)) - s)) hr' (by omega) a
              simpa [show t - 1 - (t - 1 - ((d + (t - 1 - r)) - s)) = d + (t - 1 - r) - s by omega]
                using hη'
            · rfl
          simp [hα0, hβ0]
        rw [Finset.sum_eq_single d (fun s hs hne ↦ hzero_other s hs hne)
          (fun hdmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hdmem)] at hζl
        have hαd : α d (l, a) = 0 := by
          dsimp [α, l]
          split_ifs with hlt
          · exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
          · rfl
        have hβd : β d (l, a) = η (⟨t - 1 - r, by omega⟩, a) := by
          dsimp [β, l]
          split_ifs with h
          · simp
          · exfalso; apply h; exact ⟨Nat.le_add_right _ _, by omega⟩
        simpa [hlead, hαd, hβd] using hζl
    have hη : η = 0 := by
      ext ⟨k, a⟩
      simpa [show t - 1 - (t - 1 - (k : ℕ)) = (k : ℕ) by omega] using
        hη_rev (t - 1 - (k : ℕ)) (by omega) a
    have hξB : ∀ r (hr : r < d), ∀ a : m, (ξ ᵥ* (A ^ r * B)) a = 0 := fun r ↦ by
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr a
        let l : Fin (t + d) := ⟨d - 1 - r, by omega⟩
        have hζl : (∑ s ∈ Finset.range (d + 1), A.charpoly.coeff s • (α s + β s)) (l, a) = 0 :=
          congrFun hζ0 (l, a)
        rw [Finset.sum_apply] at hζl
        have hβ_all : ∀ s, β s (l, a) = 0 := fun s ↦ by
          dsimp [β]
          split_ifs
          · exact congrFun hη _
          · rfl
        have hzero_other : ∀ s ∈ Finset.range (d + 1), s ≠ d →
            (A.charpoly.coeff s • (α s + β s)) (l, a) = 0 := by
          intro s hs hsne
          have hsd : s < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hsne
          have hα0 : α s (l, a) = 0 := by
            dsimp [α, l]
            split_ifs with h
            · exact ih (s - 1 - (d - 1 - r)) (by omega) (by omega) a
            · rfl
          simp [hα0, hβ_all s]
        rw [Finset.sum_eq_single d (fun s hs hne ↦ hzero_other s hs hne)
          (fun hdmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hdmem)] at hζl
        have hαd : α d (l, a) = (ξ ᵥ* (A ^ r * B)) a := by
          dsimp [α, l]
          split_ifs with hlt
          · simp [show d - 1 - (d - 1 - r) = r by omega]
          · exfalso; apply hlt; omega
        simpa [hlead, hαd, hβ_all d] using hζl
    have hξ : ξ = 0 := by
      let S : Submodule K (n → K) :=
        { carrier := {y | ξ ⬝ᵥ y = 0}
          zero_mem' := dotProduct_zero ξ
          add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
            simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢; rw [dotProduct_add, hy₁, hy₂, add_zero]
          smul_mem' := fun c {y} hy ↦ by
            simp only [Set.mem_ofPred_eq] at hy ⊢; rw [dotProduct_smul, hy, smul_zero] }
      have hreach : reachableSubmoduleUpTo A B d ≤ S := by
        rw [reachableSubmoduleUpTo_def]
        refine iSup₂_le fun r hr ↦ ?_
        rintro _ ⟨v, rfl⟩
        change ξ ⬝ᵥ ((A ^ r * B) *ᵥ v) = 0
        rw [dotProduct_mulVec]
        exact Finset.sum_eq_zero fun a _ ↦ by rw [hξB r (Finset.mem_range.mp hr) a, zero_mul]
      have htop : reachableSubmoduleUpTo A B d = ⊤ :=
        isControllable_iff_reachableSubmoduleUpTo_card.mp hctrl
      rw [htop] at hreach
      ext i
      have hi : ξ ⬝ᵥ Pi.single i (1 : K) = 0 := hreach trivial
      simpa using hi
    rw [hξ, hη]
    ext (i | q) <;> rfl
  have hrank : M.rank = Fintype.card (n ⊕ (Fin t × m)) :=
    (M.rank_eq_card_iff_vecMul_injective).mpr hinj
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [_root_.Matrix.finrank_range_mulVecLin, hrank, Module.finrank_fintype_fun_eq_card]

/-- Full-row-rank form of `PaperLib.Matrix.surjective_stateInputMatrix_of_isControllable`. -/
theorem rank_stateInputMatrix_of_isControllable
    {K n m : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]
    {t T : ℕ} {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {x₀ : n → K}
    {u : Fin T → m → K} (hctrl : IsControllable A B)
    (hPE : IsPersistentlyExciting (t + Fintype.card n) u) :
    (stateInputMatrix t ((Nat.le_add_right t (Fintype.card n)).trans hPE.le) A B x₀ u).rank =
      Fintype.card n + t * Fintype.card m := by
  have hsurj := surjective_stateInputMatrix_of_isControllable (x₀ := x₀) hctrl hPE
  rw [← _root_.Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- **Willems' Fundamental Lemma (controllable state-space form).** If `(A, B)` is controllable,
`(stackTraj u, stackTraj y) ∈ ltiBehavior A B C D T`, and `u` is persistently exciting of order
`t + Fintype.card n`, then `ioHankelSpan t ht u y = ltiBehavior A B C D t`. -/
theorem willems_fundamental_lemma_of_isControllable
    {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]
    {t T : ℕ} {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} {u : Fin T → m → K} {y : Fin T → p → K}
    (hctrl : IsControllable A B)
    (hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D T)
    (hPE : IsPersistentlyExciting (t + Fintype.card n) u) :
    ioHankelSpan t ((Nat.le_add_right t (Fintype.card n)).trans hPE.le) u y =
      ltiBehavior A B C D t := by
  let ht := (Nat.le_add_right t (Fintype.card n)).trans hPE.le
  refine le_antisymm (ioHankelSpan_le_ltiBehavior hmem ht) ?_
  obtain ⟨x₀, hx₀⟩ := stackTraj_mem_ltiBehavior_iff.mp hmem
  let u_ext : ℕ → m → K := fun k ↦ if hk : k < T then u ⟨k, hk⟩ else 0
  rintro ⟨u_s, y_s⟩ hlti
  obtain ⟨x_init, rfl⟩ := mem_ltiBehavior_iff.mp hlti
  obtain ⟨g, hg⟩ := surjective_stateInputMatrix_of_isControllable (x₀ := x₀) hctrl hPE
    (Sum.elim x_init u_s)
  have hgx : ∑ j : Fin (T - t + 1), g j • controlTrajectory A B x₀ u_ext j = x_init := by
    ext i
    have hi := congrFun hg (Sum.inl i)
    simpa [_root_.Matrix.mulVec, dotProduct, mul_comm] using hi
  have hgu : hankelMatrix t ht u *ᵥ g = u_s := by
    ext q
    exact congrFun hg (Sum.inr q)
  have hcol_y : ∀ j : Fin (T - t + 1),
      (hankelMatrix t ht y).col j =
        observabilityMatrixUpTo A C t *ᵥ controlTrajectory A B x₀ u_ext j +
          impulseToeplitz A B C D t *ᵥ (hankelMatrix t ht u).col j := by
    intro j
    have hyj : (hankelMatrix t ht y).col j =
        stackTraj (fun i : Fin t ↦
          ltiOutput A B C D (controlTrajectory A B x₀ u_ext j)
            (fun k ↦ u_ext ((j : ℕ) + k)) i) := by
      rw [hankelMatrix_col, stackTraj_eq_iff]
      ext i a
      have hlt : (i : ℕ) + (j : ℕ) < T := by omega
      have h1 := hx₀ ⟨(i : ℕ) + (j : ℕ), hlt⟩
      simp only at h1
      rw [h1, show (i : ℕ) + (j : ℕ) = (j : ℕ) + (i : ℕ) by omega, ltiOutput_add_time]
    have huj : (hankelMatrix t ht u).col j =
        stackTraj (fun i : Fin t ↦ u_ext ((j : ℕ) + i)) := by
      rw [hankelMatrix_col, stackTraj_eq_iff]
      ext i a
      simp [u_ext, show (j : ℕ) + (i : ℕ) < T by omega, Nat.add_comm]
    rw [hyj, huj, stackTraj_ltiOutput_eq]
  have hgy : hankelMatrix t ht y *ᵥ g =
      observabilityMatrixUpTo A C t *ᵥ x_init + impulseToeplitz A B C D t *ᵥ u_s := by
    have hsum_y : hankelMatrix t ht y *ᵥ g =
        ∑ j : Fin (T - t + 1), g j • (hankelMatrix t ht y).col j := by
      ext q; simp [_root_.Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hsum_u : hankelMatrix t ht u *ᵥ g =
        ∑ j : Fin (T - t + 1), g j • (hankelMatrix t ht u).col j := by
      ext q; simp [_root_.Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum_y]
    simp_rw [hcol_y, smul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← hgx, ← mulVecLin_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, mulVecLin_apply]
    · rw [← hgu, hsum_u, ← mulVecLin_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, mulVecLin_apply]
  exact (mem_ioHankelSpan_iff ht u y).mpr ⟨g, hgu, hgy⟩

/-- **Willems' Fundamental Lemma (general behavioral form).** For any `(A, B, C, D)` satisfying
`IsBehaviorallyControllable A B C` and any trajectory `(stackTraj u, stackTraj y) ∈ ltiBehavior A B
C D T`, if `u` is persistently exciting of order `t + minimalOrder A C`, then `ioHankelSpan t ht u y
= ltiBehavior A B C D t`. -/
theorem willems_fundamental_lemma
    {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {t T : ℕ} {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} {u : Fin T → m → K} {y : Fin T → p → K}
    (hbc : IsBehaviorallyControllable A B C)
    (hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D T)
    (hPE : IsPersistentlyExciting (t + minimalOrder A C) u) :
    ioHankelSpan t ((Nat.le_add_right t (minimalOrder A C)).trans hPE.le) u y =
      ltiBehavior A B C D t := by
  obtain ⟨_, A_bar, B_bar, C_bar, _, _, _, _, _, _, _, _, hbeh, _, hctrl⟩ :=
    exists_observable_realization_same_ltiBehavior A B C D
  have hPE' : IsPersistentlyExciting (t + Fintype.card (Fin (minimalOrder A C))) u := by
    simpa [Fintype.card_fin] using hPE
  have hmem' : (stackTraj u, stackTraj y) ∈ ltiBehavior A_bar B_bar C_bar D T := by
    rwa [hbeh T]
  rw [← hbeh t]
  exact willems_fundamental_lemma_of_isControllable (hctrl hbc) hmem' hPE'

/-- **Willems' Fundamental Lemma (`Sum.elim` form).** -/
theorem willems_fundamental_lemma_sumElim
    {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {t T : ℕ} {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} {u : Fin T → m → K} {y : Fin T → p → K}
    (hbc : IsBehaviorallyControllable A B C)
    (hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D T)
    (hPE : IsPersistentlyExciting (t + minimalOrder A C) u) :
    Submodule.map (signalSumStackEquiv K t m p).toLinearMap
        (LinearMap.range
          (hankelMatrix t ((Nat.le_add_right t (minimalOrder A C)).trans hPE.le)
            (fun k ↦ Sum.elim (u k) (y k))).mulVecLin) =
      ltiBehavior A B C D t := by
  rw [map_signalSumStackEquiv_range_hankelMatrix_sumElim]
  exact willems_fundamental_lemma hbc hmem hPE

end WillemsFundamentalLemma

/-! ### Partitioned past/future trajectory representation and continuation -/

section PartitionedPrediction

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype p]

/-- **Partitioned past/future trajectory equivalence.** Under behavioral controllability and
persistency of excitation of order `T_ini + N + minimalOrder A C`, a concatenated trajectory
`(appendTraj u_ini u_f, appendTraj y_ini y_f)` lies in `ltiBehavior A B C D (T_ini + N)` iff
there exists `g` solving the four partitioned Hankel equations `(U_p, Y_p, U_f, Y_f) g = (u_ini,
y_ini, u_f, y_f)`. -/
theorem exists_g_past_future_iff_mem_ltiBehavior [Fintype m]
    {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} {T_ini N T : ℕ} {u_d : Fin T → m → K} {y_d : Fin T → p → K}
    (hbc : IsBehaviorallyControllable A B C)
    (hd : (stackTraj u_d, stackTraj y_d) ∈ ltiBehavior A B C D T)
    (hPE : IsPersistentlyExciting (T_ini + N + minimalOrder A C) u_d)
    (h : T_ini + N ≤ T)
    (u_ini : Fin T_ini → m → K) (u_f : Fin N → m → K)
    (y_ini : Fin T_ini → p → K) (y_f : Fin N → p → K) :
    (stackTraj (appendTraj u_ini u_f), stackTraj (appendTraj y_ini y_f)) ∈
        ltiBehavior A B C D (T_ini + N) ↔
      ∃ g : Fin (T - (T_ini + N) + 1) → K,
        hankelPast T_ini N h u_d *ᵥ g = stackTraj u_ini ∧
          hankelPast T_ini N h y_d *ᵥ g = stackTraj y_ini ∧
            hankelFuture T_ini N h u_d *ᵥ g = stackTraj u_f ∧
              hankelFuture T_ini N h y_d *ᵥ g = stackTraj y_f := by
  have hw := willems_fundamental_lemma hbc hd hPE
  rw [← hw, mem_ioHankelSpan_iff]
  refine exists_congr fun g ↦ ?_
  rw [hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff,
    hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff]
  tauto

/-- **Uniqueness of partitioned future output prediction.** When `systemLag A C ≤ T_ini`, any `g`
matching the past window `(u_ini, y_ini)` and future input `u_f` reproduces the true future output
`y_f`. -/
theorem hankelFuture_mulVec_eq_of_systemLag_le [Fintype m]
    {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} {T_ini N T : ℕ} {u_d : Fin T → m → K} {y_d : Fin T → p → K}
    (hd : (stackTraj u_d, stackTraj y_d) ∈ ltiBehavior A B C D T)
    (h : T_ini + N ≤ T) (hlag : systemLag A C ≤ T_ini)
    {u_ini : Fin T_ini → m → K} {u_f : Fin N → m → K}
    {y_ini : Fin T_ini → p → K} {y_f : Fin N → p → K}
    (hmem : (stackTraj (appendTraj u_ini u_f), stackTraj (appendTraj y_ini y_f)) ∈
      ltiBehavior A B C D (T_ini + N))
    {g : Fin (T - (T_ini + N) + 1) → K}
    (hUp : hankelPast T_ini N h u_d *ᵥ g = stackTraj u_ini)
    (hYp : hankelPast T_ini N h y_d *ᵥ g = stackTraj y_ini)
    (hUf : hankelFuture T_ini N h u_d *ᵥ g = stackTraj u_f) :
    hankelFuture T_ini N h y_d *ᵥ g = stackTraj y_f := by
  let y_g : Fin N → p → K := (stackTrajLinearEquiv K N p).symm (hankelFuture T_ini N h y_d *ᵥ g)
  have hy_g : stackTraj y_g = hankelFuture T_ini N h y_d *ᵥ g := by
    rw [← stackTrajLinearEquiv_apply K N p]
    exact (stackTrajLinearEquiv K N p).apply_symm_apply _
  have hgu : hankelMatrix (T_ini + N) h u_d *ᵥ g = stackTraj (appendTraj u_ini u_f) :=
    (hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff h u_d g u_ini u_f).mpr ⟨hUp, hUf⟩
  have hgy : hankelMatrix (T_ini + N) h y_d *ᵥ g = stackTraj (appendTraj y_ini y_g) :=
    (hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff h y_d g y_ini y_g).mpr ⟨hYp, hy_g.symm⟩
  have hspan : (stackTraj (appendTraj u_ini u_f), stackTraj (appendTraj y_ini y_g)) ∈
      ltiBehavior A B C D (T_ini + N) :=
    ioHankelSpan_le_ltiBehavior hd h ((mem_ioHankelSpan_iff h u_d y_d).mpr ⟨g, hgu, hgy⟩)
  have heq : y_g = y_f := eq_future_output_of_systemLag_le hlag hspan hmem
  rw [← hy_g, heq]

end PartitionedPrediction

/-! ### Concrete `ℚ` positive and hypothesis-sharpness witnesses -/

section Witnesses

/-- Positive witness over `ℚ`: a controllable `Fin 2` shift system with length-`5` PE input of
order `3 = 1 + 2` satisfies Willems' Fundamental Lemma `ioHankelSpan 1 _ u y = ltiBehavior A B C D
1`. -/
private theorem exists_willems_fin_two_rat_witness :
    ∃ (A : _root_.Matrix (Fin 2) (Fin 2) ℚ) (B : _root_.Matrix (Fin 2) (Fin 1) ℚ)
      (C : _root_.Matrix (Fin 1) (Fin 2) ℚ) (D : _root_.Matrix (Fin 1) (Fin 1) ℚ)
      (u : Fin 5 → Fin 1 → ℚ) (y : Fin 5 → Fin 1 → ℚ),
      IsControllable A B ∧
        IsPersistentlyExciting (1 + Fintype.card (Fin 2)) u ∧
        (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D 5 ∧
        ioHankelSpan 1 (by decide) u y = ltiBehavior A B C D 1 := by
  let A : _root_.Matrix (Fin 2) (Fin 2) ℚ :=
    _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : _root_.Matrix (Fin 2) (Fin 1) ℚ := _root_.Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : _root_.Matrix (Fin 1) (Fin 2) ℚ := _root_.Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let D : _root_.Matrix (Fin 1) (Fin 1) ℚ := 0
  let u : Fin 5 → Fin 1 → ℚ := fun k _ ↦ if k = 2 then 1 else 0
  let u_ext : ℕ → Fin 1 → ℚ := fun k ↦ if hk : k < 5 then u ⟨k, hk⟩ else 0
  let y : Fin 5 → Fin 1 → ℚ := fun k ↦ ltiOutput A B C D 0 u_ext k
  have hctrl : IsControllable A B := by
    rw [isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    intro x
    have hb0 : B *ᵥ (fun _ ↦ x 1) ∈ reachableSubmoduleUpTo A B (Fintype.card (Fin 2)) := by
      simpa using pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := A) (B := B)
        (k := 0) (by decide) (fun _ ↦ x 1)
    have hb1 : (A ^ 1 * B) *ᵥ (fun _ ↦ x 0) ∈
        reachableSubmoduleUpTo A B (Fintype.card (Fin 2)) :=
      pow_mul_mulVec_mem_reachableSubmoduleUpTo (k := 1) (by decide) (fun _ ↦ x 0)
    have hx : x = B *ᵥ (fun _ ↦ x 1) + (A ^ 1 * B) *ᵥ (fun _ ↦ x 0) := by
      ext i; fin_cases i <;> simp [A, B, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct]
    rw [hx]; exact add_mem hb0 hb1
  have hPE : IsPersistentlyExciting (1 + Fintype.card (Fin 2)) u := by
    rw [isPersistentlyExciting_iff_surjective_mulVecLin]
    refine ⟨by decide, fun z ↦ ⟨fun j ↦ z (⟨2 - (j : ℕ), by
      simp only [Fintype.card_fin] at *; omega⟩, 0), ?_⟩⟩
    ext ⟨i, a⟩
    fin_cases a
    rw [mulVecLin_apply, _root_.Matrix.mulVec, dotProduct,
      ← Equiv.sum_comp (finCongr (by simp : 3 = 5 - (1 + Fintype.card (Fin 2)) + 1))]
    fin_cases i <;> simp [u, Fin.sum_univ_three]
  have hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D 5 := by
    rw [stackTraj_mem_ltiBehavior_iff]
    refine ⟨0, fun k ↦ ?_⟩
    simp only [y]
    exact ltiOutput_congr fun t ht ↦ by simp [u_ext, show t < 5 by omega]
  exact ⟨A, B, C, D, u, y, hctrl, hPE, hmem,
    willems_fundamental_lemma_of_isControllable hctrl hmem hPE⟩

/-- Sharpness witness 1: dropping `IsBehaviorallyControllable` causes Willems' Fundamental Lemma
to fail even when `u` is persistently exciting of order `t + minimalOrder A C`. -/
private theorem exists_willems_uncontrollable_sharpness_rat_witness :
    ∃ (A : _root_.Matrix (Fin 1) (Fin 1) ℚ) (B : _root_.Matrix (Fin 1) (Fin 1) ℚ)
      (C : _root_.Matrix (Fin 1) (Fin 1) ℚ) (D : _root_.Matrix (Fin 1) (Fin 1) ℚ)
      (u : Fin 3 → Fin 1 → ℚ) (y : Fin 3 → Fin 1 → ℚ),
      ¬ IsBehaviorallyControllable A B C ∧
        IsPersistentlyExciting (1 + minimalOrder A C) u ∧
        (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D 3 ∧
        ioHankelSpan 1 (by decide) u y ≠ ltiBehavior A B C D 1 := by
  let A : _root_.Matrix (Fin 1) (Fin 1) ℚ := 1
  let B : _root_.Matrix (Fin 1) (Fin 1) ℚ := 0
  let C : _root_.Matrix (Fin 1) (Fin 1) ℚ := 1
  let D : _root_.Matrix (Fin 1) (Fin 1) ℚ := 0
  let u : Fin 3 → Fin 1 → ℚ := fun k _ ↦ if k = 1 then 1 else 0
  let y : Fin 3 → Fin 1 → ℚ := 0
  have hobs : IsObservable A C := by
    rw [isObservable_iff_forall_eq_zero]
    intro v hv; ext i; fin_cases i; simpa [C] using congrFun (hv 0) 0
  have hord : minimalOrder A C = 1 := by
    simpa using (minimalOrder_eq_card_iff_isObservable A C).mpr hobs
  have hnbc : ¬ IsBehaviorallyControllable A B C := by
    rw [isBehaviorallyControllable_iff_isControllable_of_isObservable hobs, isControllable_iff,
      Submodule.eq_top_iff']
    intro htop
    have h1 : (1 : Fin 1 → ℚ) ∈ reachableSubmodule A B := htop (1 : Fin 1 → ℚ)
    have hbot : reachableSubmodule A B = ⊥ := by
      rw [reachableSubmodule_def, eq_bot_iff]
      refine iSup_le fun k ↦ ?_
      rintro _ ⟨v, rfl⟩
      simp [B]
    rw [hbot, Submodule.mem_bot] at h1
    simpa using congrFun h1 0
  have hPE : IsPersistentlyExciting (1 + minimalOrder A C) u := by
    rw [hord, isPersistentlyExciting_iff_surjective_mulVecLin]
    refine ⟨by decide, fun z ↦ ⟨fun j ↦ if j = 0 then z (1, 0) else z (0, 0), ?_⟩⟩
    ext ⟨i, a⟩; fin_cases a; fin_cases i <;> simp [u, _root_.Matrix.mulVec, dotProduct]
  have hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D 3 := by
    rw [stackTraj_mem_ltiBehavior_iff]
    refine ⟨0, fun k ↦ ?_⟩
    have h0 : controlTrajectory A B 0 (fun t ↦ if ht : t < 3 then u ⟨t, ht⟩ else 0) k = 0 := by
      rw [controlTrajectory_eq_pow_add_sum]
      simp [B]
    ext i; simp [y, ltiOutput_apply, D, h0]
  have hneq : ioHankelSpan 1 (by decide) u y ≠ ltiBehavior A B C D 1 := by
    intro heq
    have hpt : (0, stackTraj (fun _ : Fin 1 ↦ (1 : Fin 1 → ℚ))) ∈ ltiBehavior A B C D 1 := by
      rw [mem_ltiBehavior_iff]
      refine ⟨1, ?_⟩
      ext ⟨k, i⟩; fin_cases k; fin_cases i; simp [observabilityMatrixUpTo_mulVec_apply, C]
    rw [← heq, mem_ioHankelSpan_iff] at hpt
    obtain ⟨g, _, hgy⟩ := hpt
    have h0 := congrFun hgy (0, 0)
    simp [y, _root_.Matrix.mulVec, dotProduct] at h0
  exact ⟨A, B, C, D, u, y, hnbc, hPE, hmem, hneq⟩

/-- Sharpness witness 2: lowering persistency of excitation from `t + n` to `t + n - 1` causes
Willems' Fundamental Lemma to fail even for a controllable and observable `Fin 1` system. -/
private theorem exists_willems_pe_order_sharpness_rat_witness :
    ∃ (A : _root_.Matrix (Fin 1) (Fin 1) ℚ) (B : _root_.Matrix (Fin 1) (Fin 1) ℚ)
      (C : _root_.Matrix (Fin 1) (Fin 1) ℚ) (D : _root_.Matrix (Fin 1) (Fin 1) ℚ)
      (u : Fin 2 → Fin 1 → ℚ) (y : Fin 2 → Fin 1 → ℚ),
      IsControllable A B ∧ IsObservable A C ∧
        IsPersistentlyExciting (1 + minimalOrder A C - 1) u ∧
        (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D 2 ∧
        ioHankelSpan 1 (by decide) u y ≠ ltiBehavior A B C D 1 := by
  let A : _root_.Matrix (Fin 1) (Fin 1) ℚ := 0
  let B : _root_.Matrix (Fin 1) (Fin 1) ℚ := 1
  let C : _root_.Matrix (Fin 1) (Fin 1) ℚ := 1
  let D : _root_.Matrix (Fin 1) (Fin 1) ℚ := 0
  let u : Fin 2 → Fin 1 → ℚ := fun _ _ ↦ 1
  let y : Fin 2 → Fin 1 → ℚ := fun _ _ ↦ 1
  have hctrl : IsControllable A B := by
    rw [isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hx : x = (A ^ 0 * B) *ᵥ x := by simp [B]
    rw [hx]
    exact pow_mul_mulVec_mem_reachableSubmodule A B 0 x
  have hobs : IsObservable A C := by
    rw [isObservable_iff_forall_eq_zero]
    intro v hv; ext i; fin_cases i; simpa [C] using congrFun (hv 0) 0
  have hord : minimalOrder A C = 1 := by
    simpa using (minimalOrder_eq_card_iff_isObservable A C).mpr hobs
  have hPE : IsPersistentlyExciting (1 + minimalOrder A C - 1) u := by
    rw [hord, show 1 + 1 - 1 = 1 by decide, isPersistentlyExciting_iff_surjective_mulVecLin]
    refine ⟨by decide, fun z ↦ ⟨fun j ↦ if j = 0 then z (0, 0) else 0, ?_⟩⟩
    ext ⟨i, a⟩; fin_cases a; fin_cases i; simp [u, _root_.Matrix.mulVec, dotProduct]
  have hmem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D 2 := by
    rw [stackTraj_mem_ltiBehavior_iff]
    refine ⟨1, fun k ↦ ?_⟩
    fin_cases k <;> ext i <;> fin_cases i <;>
      simp [A, B, C, D, u, y, ltiOutput_apply, controlTrajectory_zero, controlTrajectory_succ]
  have hneq : ioHankelSpan 1 (by decide) u y ≠ ltiBehavior A B C D 1 := by
    intro heq
    have hpt : (0, stackTraj (fun _ : Fin 1 ↦ (1 : Fin 1 → ℚ))) ∈ ltiBehavior A B C D 1 := by
      rw [mem_ltiBehavior_iff]
      refine ⟨1, ?_⟩
      ext ⟨k, i⟩; fin_cases k; fin_cases i; simp [observabilityMatrixUpTo_mulVec_apply, C]
    rw [← heq, mem_ioHankelSpan_iff] at hpt
    obtain ⟨g, hgu, hgy⟩ := hpt
    have h0 := congrFun hgu (0, 0)
    have h1 := congrFun hgy (0, 0)
    simp [u, y, _root_.Matrix.mulVec, dotProduct] at h0 h1
    linarith
  exact ⟨A, B, C, D, u, y, hctrl, hobs, hPE, hmem, hneq⟩

end Witnesses

end PaperLib.Matrix
