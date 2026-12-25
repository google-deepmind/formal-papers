module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.GroupTheory.Nilpotent.MalcevBasis
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Homotopy.Contractible

/-!
# Hall Polynomial Mal'cev Completion of Finitely Generated Torsion-Free Nilpotent Groups

Standard Lean axioms construction of the Mal'cev completion of any finitely generated,
torsion-free nilpotent group $\Gamma$ of Hirsch length $d := h(\Gamma)$: using Hall's rational
multiplication and powering polynomials relative to a Mal'cev basis of $\Gamma$, the polynomial
group law extends uniquely from $\mathbb{Z}^d$ to $\mathbb{R}^d$, equipping $\mathbb{R}^d$ with
a connected, simply connected, nilpotent, Hausdorff, second-countable smooth real Lie-group
structure in which $\Gamma \cong \mathbb{Z}^d$ embeds as a uniform lattice.

## Main declarations

- `LieGroup.exists_malcevCompletion_of_fg_isNilpotent_isMulTorsionFree`: existence of a
  connected, simply connected, nilpotent smooth real Lie-group Mal'cev completion $G$ modeled on
  $\mathbb{R}^{h(\Gamma)}$ with a uniform lattice $N \le G$ isomorphic to $\Gamma$ (proved under
  standard Lean axioms).

## References

* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace LieGroup

@[ext]
private structure HallCarrier (d : ℕ) where
  coord : EuclideanSpace ℝ (Fin d)

private instance hallNonempty (d : ℕ) : Nonempty (HallCarrier d) := ⟨⟨0⟩⟩

private def hallEquiv (d : ℕ) : HallCarrier d ≃ EuclideanSpace ℝ (Fin d) where
  toFun := HallCarrier.coord
  invFun := HallCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

private local instance hallTopologicalSpace (d : ℕ) : TopologicalSpace (HallCarrier d) :=
  TopologicalSpace.induced (hallEquiv d) inferInstance

private def hallHomeo (d : ℕ) : HallCarrier d ≃ₜ EuclideanSpace ℝ (Fin d) where
  toEquiv := hallEquiv d
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private noncomputable local instance hallChartedSpace (d : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (HallCarrier d) :=
  (hallHomeo d).isOpenEmbedding.singletonChartedSpace

private lemma mvEval_aeval {σ τ : Type*} (f : σ → ℚ) (g : τ → MvPolynomial σ ℚ)
    (p : MvPolynomial τ ℚ) :
    MvPolynomial.eval f (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval f (g s)) p := by
  rw [MvPolynomial.map_aeval]
  have hcomp : (MvPolynomial.eval f).comp (algebraMap ℚ (MvPolynomial σ ℚ)) = RingHom.id ℚ := by
    ext q; simp
  rw [hcomp]
  rfl

private lemma mvEval₂_aeval {σ τ : Type*} (f : σ → ℝ) (g : τ → MvPolynomial σ ℚ)
    (p : MvPolynomial τ ℚ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) f (MvPolynomial.aeval g p) =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ)
        (fun s ↦ MvPolynomial.eval₂ (algebraMap ℚ ℝ) f (g s)) p := by
  rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.map_aeval]
  have hcomp : (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) f).comp
      (algebraMap ℚ (MvPolynomial σ ℚ)) = algebraMap ℚ ℝ := by
    ext q; simp
  rw [hcomp, MvPolynomial.coe_eval₂Hom]

private lemma mvEval_congr {σ : Type*} {f g : σ → ℚ} (p : MvPolynomial σ ℚ) (h : f = g) :
    MvPolynomial.eval f p = MvPolynomial.eval g p :=
  congrArg (MvPolynomial.eval · p) h

private lemma mvEval₂_congr {σ : Type*} {f g : σ → ℝ} (p : MvPolynomial σ ℚ) (h : f = g) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) f p = MvPolynomial.eval₂ (algebraMap ℚ ℝ) g p :=
  congrArg (MvPolynomial.eval₂ (algebraMap ℚ ℝ) · p) h

private lemma eval₂_rat_real_eq {σ : Type*} (p : MvPolynomial σ ℚ) (f : σ → ℚ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun s ↦ (f s : ℝ)) p =
      (MvPolynomial.eval f p : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p₁ s ih => simp [ih]

private lemma mvPolynomial_eq_zero_of_eval_int_eq_zero :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℚ),
      (∀ x : Fin n → ℤ, MvPolynomial.eval (fun i ↦ (x i : ℚ)) p = 0) → p = 0 := by
  intro n; induction n with
  | zero =>
    intro p hp
    have h0 : p = MvPolynomial.C (p.coeff 0) := by
      ext m; rw [Subsingleton.elim m 0, MvPolynomial.coeff_C, ite_eq_left rfl]
    have hp0 := hp Fin.elim0
    rw [h0, (show (fun i : Fin 0 ↦ ((Fin.elim0 i : ℤ) : ℚ)) = 0 from Subsingleton.elim _ _),
      MvPolynomial.eval_C] at hp0
    rw [h0, hp0, map_zero]
  | succ n ih =>
    intro p hp; apply (MvPolynomial.finSuccEquiv ℚ n).injective; rw [map_zero]
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (fun a b h ↦ Int.cast_injective (MvPolynomial.C_injective (Fin n) ℚ h)) fun z ↦ ?_)
    change Polynomial.IsRoot ((MvPolynomial.finSuccEquiv ℚ n) p) (MvPolynomial.C (z : ℚ))
    rw [Polynomial.IsRoot.def]; refine ih _ fun s ↦ ?_
    let φ : MvPolynomial (Fin n) ℚ →+* ℚ := MvPolynomial.eval (fun i ↦ (s i : ℚ))
    have hhom := Polynomial.hom_eval₂ ((MvPolynomial.finSuccEquiv ℚ n) p)
      (RingHom.id _) φ (MvPolynomial.C (z : ℚ))
    rw [Polynomial.eval₂_id, RingHom.comp_id, ← Polynomial.eval_map] at hhom; rw [hhom]
    change Polynomial.eval (MvPolynomial.eval (fun i ↦ (s i : ℚ)) (MvPolynomial.C (z : ℚ)))
      (Polynomial.map _ ((MvPolynomial.finSuccEquiv ℚ n) p)) = 0
    rw [MvPolynomial.eval_C, ← MvPolynomial.eval_eq_eval_mv_eval']
    have hcons : Fin.cons (z : ℚ) (fun i : Fin n ↦ (s i : ℚ)) =
        fun i : Fin (n + 1) ↦ ((Fin.cons (α := fun _ ↦ ℤ) z s i : ℤ) : ℚ) := by
      ext i; induction i using Fin.cases <;> simp
    rw [hcons]; exact hp (Fin.cons z s)

private lemma mvPolynomial_eval_real_congr {σ : Type*} [Finite σ]
    {p q : MvPolynomial σ ℚ}
    (h : ∀ x : σ → ℤ,
      MvPolynomial.eval (fun s ↦ (x s : ℚ)) p = MvPolynomial.eval (fun s ↦ (x s : ℚ)) q)
    (v : σ → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) v p = MvPolynomial.eval₂ (algebraMap ℚ ℝ) v q := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hpq : p = q := sub_eq_zero.mp <| (MvPolynomial.renameEquiv ℚ e).injective <| by
    rw [map_zero]; refine mvPolynomial_eq_zero_of_eval_int_eq_zero (Fintype.card σ) _ fun y ↦ ?_
    change MvPolynomial.eval (fun i ↦ (y i : ℚ)) (MvPolynomial.rename e (p - q)) = 0
    rw [map_sub, map_sub, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    simpa [Function.comp_def] using sub_eq_zero.mpr (h (fun s ↦ y (e s)))
  rw [hpq]

private lemma contDiff_mvPolynomial_eval_real {d : ℕ} (p : MvPolynomial (Fin d) ℚ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i ↦ x.ofLp i) p) := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using contDiff_const
  | add _ _ ih₁ ih₂ => simpa only [MvPolynomial.eval₂_add] using ih₁.add ih₂
  | mul_X _ i ih =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
      ih.mul (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := i))

private lemma contDiff_mvPolynomial_eval_prod {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin d) ℚ) :
    ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      MvPolynomial.eval₂ (algebraMap ℚ ℝ)
        (Sum.elim (fun i ↦ xy.1.ofLp i) (fun i ↦ xy.2.ofLp i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using contDiff_const
  | add p₁ p₂ ih₁ ih₂ =>
    have hfun : (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          (Sum.elim (fun i ↦ xy.1.ofLp i) (fun i ↦ xy.2.ofLp i)) (p₁ + p₂)) =
        (fun xy ↦ MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (Sum.elim (fun i ↦ xy.1.ofLp i) (fun i ↦ xy.2.ofLp i)) p₁ +
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (Sum.elim (fun i ↦ xy.1.ofLp i) (fun i ↦ xy.2.ofLp i)) p₂) :=
      funext fun _ ↦ by simp only [MvPolynomial.eval₂_add]
    rw [hfun]; exact ih₁.add ih₂
  | mul_X p₁ s ih =>
    have hmul_eq : ∀ g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ xy, MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          (Sum.elim (fun i ↦ xy.1.ofLp i) (fun i ↦ xy.2.ofLp i)) (p₁ * MvPolynomial.X s) =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (Sum.elim (fun i ↦ xy.1.ofLp i) (fun i ↦ xy.2.ofLp i)) p₁ * g xy) →
        ContDiff ℝ ∞ g →
        ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (Sum.elim (fun i ↦ xy.1.ofLp i) (fun i ↦ xy.2.ofLp i)) (p₁ * MvPolynomial.X s)) :=
      fun g hfg hg ↦ (funext hfg) ▸ ih.mul hg
    rcases s with i | i
    · exact hmul_eq (fun xy ↦ xy.1.ofLp i)
        (fun xy ↦ by simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Sum.elim_inl])
        ((contDiff_piLp_apply (𝕜 := ℝ) 2 (i := i)).comp contDiff_fst)
    · exact hmul_eq (fun xy ↦ xy.2.ofLp i)
        (fun xy ↦ by simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Sum.elim_inr])
        ((contDiff_piLp_apply (𝕜 := ℝ) 2 (i := i)).comp contDiff_snd)

private lemma hall_malcevProd_split {G : Type*} [Group G] :
    ∀ {m : ℕ} (k : ℕ) (a : Fin m → G) (x : Fin m → ℤ),
      Group.malcevProd a x =
        Group.malcevProd a (fun j ↦ if j.val < k then x j else 0) *
          Group.malcevProd a (fun j ↦ if k ≤ j.val then x j else 0)
  | 0, _, _, _ => by simp
  | m + 1, k, a, x => by
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail a]
    cases k with
    | zero =>
      rw [show (fun j : Fin (m + 1) ↦ if j.val < 0 then Fin.cons (x 0) (Fin.tail x) j else 0) = 0
          from funext fun j ↦ by simp,
        show (fun j : Fin (m + 1) ↦ if 0 ≤ j.val then Fin.cons (x 0) (Fin.tail x) j else 0) =
          Fin.cons (x 0) (Fin.tail x) from funext fun j ↦ by simp,
        Group.malcevProd_zero_right, one_mul]
    | succ k =>
      have hlo : (fun j : Fin (m + 1) ↦
          if j.val < k + 1 then Fin.cons (x 0) (Fin.tail x) j else 0) =
          Fin.cons (x 0) (fun j : Fin m ↦ if j.val < k then Fin.tail x j else 0) := by
        ext j; induction j using Fin.cases <;> simp
      have hhi : (fun j : Fin (m + 1) ↦
          if k + 1 ≤ j.val then Fin.cons (x 0) (Fin.tail x) j else 0) =
          Fin.cons 0 (fun j : Fin m ↦ if k ≤ j.val then Fin.tail x j else 0) := by
        ext j; induction j using Fin.cases <;> simp
      rw [hlo, hhi, Group.malcevProd_cons, Group.malcevProd_cons, Group.malcevProd_cons,
        zpow_zero, one_mul, hall_malcevProd_split k (Fin.tail a) (Fin.tail x), mul_assoc]

private lemma malcev_right_shift_coords {G : Type*} [Group G] {d : ℕ} {a : Fin d → G}
    (ha : Group.IsMalcevBasis a) (r : Fin d) (k : ℤ) (x : Fin d → ℤ) :
    (∀ j : Fin d, j < r → ha.coords (Group.malcevProd a x * a r ^ k) j = x j) ∧
      ha.coords (Group.malcevProd a x * a r ^ k) r = x r + k := by
  let lo : Fin d → ℤ := fun j ↦ if j < r then x j else 0
  let hi : Fin d → ℤ := fun j ↦ if r ≤ j then x j else 0
  let tail : G := Group.malcevProd a hi * a r ^ k
  have hhi_mem : Group.malcevProd a hi ∈ Group.malcevSubgroup a r.castSucc := by
    rw [Group.malcevProd_def]; refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg; by_cases hj : r ≤ j
    · exact zpow_mem (Group.a_mem_malcevSubgroup a (Fin.le_def.mp hj)) _
    · simp [hi, hj]
  have htail_mem := mul_mem hhi_mem (zpow_mem (Group.a_mem_malcevSubgroup a le_rfl) k)
  have htail_lt :=
    (ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero r.castSucc tail).mp htail_mem
  let y : Fin d → ℤ := fun j ↦ if j < r then x j else ha.coords tail j
  have hy_lo : (fun j : Fin d ↦ if j.val < r.val then y j else 0) = lo := by
    ext j; by_cases hj : j < r
    · simp [y, lo, hj, Fin.lt_def.mp hj]
    · simp [y, lo, hj, show ¬ j.val < r.val from fun h ↦ hj (Fin.lt_def.mpr h)]
  have hy_hi : (fun j : Fin d ↦ if r.val ≤ j.val then y j else 0) = ha.coords tail := by
    ext j; by_cases hj : r ≤ j
    · simp [y, Fin.le_def.mp hj, not_lt.mpr hj]
    · have hj1 : ¬ r.val ≤ j.val := fun h ↦ hj (Fin.le_def.mpr h)
      simp [hj1, htail_lt j (not_le.mp hj1)]
  have hcoords_eq : ha.coords (Group.malcevProd a x * a r ^ k) = y := by
    rw [show Group.malcevProd a x * a r ^ k = Group.malcevProd a y by
      rw [hall_malcevProd_split r.val a x, mul_assoc]
      change Group.malcevProd a lo * tail = Group.malcevProd a y
      conv_lhs =>
        rw [← ha.malcevProd_coords tail, ← hy_lo, ← hy_hi, ← hall_malcevProd_split r.val a y],
      ha.coords_malcevProd]
  refine ⟨fun j hj ↦ by rw [hcoords_eq]; simp [y, hj], ?_⟩
  rw [hcoords_eq]; simp only [y, lt_irrefl r, ↓reduceIte]
  have hi_split : Group.malcevProd a hi =
      a r ^ x r * Group.malcevProd a (fun j ↦ if r.val + 1 ≤ j.val then x j else 0) := by
    have hs := hall_malcevProd_split (r.val + 1) a hi
    have hlo_r : (fun j : Fin d ↦ if j.val < r.val + 1 then hi j else 0) =
        fun j ↦ if r = j then x r else 0 := by
      ext j; by_cases hrj : r = j
      · subst hrj; simp [hi]
      · by_cases hlt : j.val < r.val + 1
        · simp [hi, hrj, hlt, show ¬ r ≤ j from fun hle ↦ hrj (Fin.ext (by
          have : r.val ≤ j.val := hle; omega))]
        · simp [hrj, hlt]
    have hhi_r : (fun j : Fin d ↦ if r.val + 1 ≤ j.val then hi j else 0) =
        fun j ↦ if r.val + 1 ≤ j.val then x j else 0 := by
      ext j; by_cases hle : r.val + 1 ≤ j.val
      · simp [hi, hle, Fin.le_def.mpr (by omega : r.val ≤ j.val)]
      · simp [hle]
    rwa [hlo_r, hhi_r, Group.malcevProd_single] at hs
  let rem := Group.malcevProd a (fun j ↦ if r.val + 1 ≤ j.val then x j else 0)
  have hrem_mem : rem ∈ Group.malcevSubgroup a r.succ := by
    dsimp only [rem]; rw [Group.malcevProd_def]; refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg; by_cases hle : r.val + 1 ≤ j.val
    · exact zpow_mem (Group.a_mem_malcevSubgroup a hle) _
    · simp [hle]
  have hrem_r := (ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero r.succ rem).mp hrem_mem r
    r.castSucc_lt_succ
  dsimp only [tail]
  rw [ha.coords_mul_eq_add_of_mem_malcevSubgroup r hhi_mem
      (zpow_mem (Group.a_mem_malcevSubgroup a le_rfl) k), hi_split,
    ha.coords_mul_eq_add_of_mem_malcevSubgroup r
      (zpow_mem (Group.a_mem_malcevSubgroup a le_rfl) (x r))
      (Group.malcevSubgroup_succ_le a r hrem_mem),
    ha.coords_zpow_apply, ha.coords_zpow_apply, hrem_r]
  simp

private def iterRightComm {H : Type*} [Group H] : (m : ℕ) → (Fin (m + 1) → H) → H
  | 0, f => f 0
  | m + 1, f => ⁅iterRightComm m (fun j ↦ f j.castSucc), f (Fin.last (m + 1))⁆

private noncomputable def iterRightCommPoly {d : ℕ} (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ)
    (Inv : Fin d → MvPolynomial (Fin d) ℚ) :
    (m : ℕ) → Fin d → MvPolynomial (Fin (m + 1) × Fin d) ℚ
  | 0 => fun i ↦ MvPolynomial.X (0, i)
  | m + 1 =>
    let u := fun i ↦ MvPolynomial.rename (fun p : Fin (m + 1) × Fin d ↦ (p.1.castSucc, p.2))
      (iterRightCommPoly P Inv m i)
    let v := fun i ↦ MvPolynomial.X (Fin.last (m + 1), i)
    fun i ↦ MvPolynomial.aeval (Sum.elim (fun j ↦ MvPolynomial.aeval (Sum.elim u v) (P j))
      (fun j ↦ MvPolynomial.aeval (Sum.elim (fun k ↦ MvPolynomial.aeval u (Inv k))
        (fun k ↦ MvPolynomial.aeval v (Inv k))) (P j))) (P i)

private noncomputable def hallMulPt {d : ℕ} (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ)
    (u v : HallCarrier d) : HallCarrier d :=
  ⟨WithLp.toLp 2 fun i ↦ MvPolynomial.eval₂ (algebraMap ℚ ℝ)
    (Sum.elim (fun j ↦ u.coord.ofLp j) (fun j ↦ v.coord.ofLp j)) (P i)⟩

private noncomputable def hallInvPt {d : ℕ} (Inv : Fin d → MvPolynomial (Fin d) ℚ)
    (u : HallCarrier d) : HallCarrier d :=
  ⟨WithLp.toLp 2 fun i ↦ MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ u.coord.ofLp j) (Inv i)⟩

private lemma iterRightCommPoly_real_eval {d : ℕ}
    (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ) (Inv : Fin d → MvPolynomial (Fin d) ℚ)
    (G : Group (HallCarrier d))
    (hmul1 : ∀ x y : HallCarrier d, x * y = hallMulPt P x y)
    (hinv1 : ∀ x : HallCarrier d, x⁻¹ = hallInvPt Inv x) :
    ∀ (m : ℕ) (u : Fin (m + 1) → HallCarrier d) (i : Fin d),
      (iterRightComm m u).coord.ofLp i =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          (fun p : Fin (m + 1) × Fin d ↦ (u p.1).coord.ofLp p.2)
          (iterRightCommPoly P Inv m i)
  | 0, u, i => by simp [iterRightComm, iterRightCommPoly]
  | m + 1, u, i => by
    have hw := iterRightCommPoly_real_eval P Inv G hmul1 hinv1 m (fun j ↦ u j.castSucc)
    have hmul_def : ∀ x y : HallCarrier d, ∀ k, (hallMulPt P x y).coord.ofLp k =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          (Sum.elim (fun j ↦ x.coord.ofLp j) (fun j ↦ y.coord.ofLp j)) (P k) := fun _ _ _ ↦ rfl
    have hinv_def : ∀ x : HallCarrier d, ∀ k, (hallInvPt Inv x).coord.ofLp k =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ x.coord.ofLp j) (Inv k) := fun _ _ ↦ rfl
    rw [iterRightComm, commutatorElement_def, mul_assoc, hmul1, hmul1, hmul1, hinv1, hinv1,
      hmul_def]
    simp only [iterRightCommPoly, mvEval₂_aeval]
    refine mvEval₂_congr (P i) (funext fun q ↦ ?_)
    cases q with
    | inl j =>
      simp only [Sum.elim_inl]; rw [hmul_def, mvEval₂_aeval]
      exact mvEval₂_congr (P j) (funext fun t ↦ by
        cases t with
        | inl k => simp only [Sum.elim_inl, MvPolynomial.eval₂_rename]; exact hw k
        | inr k => simp)
    | inr j =>
      simp only [Sum.elim_inr]; rw [hmul_def, mvEval₂_aeval]
      exact mvEval₂_congr (P j) (funext fun t ↦ by
        cases t with
        | inl k =>
          simp only [Sum.elim_inl]; rw [hinv_def, mvEval₂_aeval]
          exact mvEval₂_congr (Inv k) (funext fun l ↦ by
            simp only [MvPolynomial.eval₂_rename]; exact hw l)
        | inr k =>
          simp only [Sum.elim_inr]; rw [hinv_def, mvEval₂_aeval]
          exact mvEval₂_congr (Inv k) (funext fun _ ↦ by simp))

private lemma iterRightCommPoly_int_eval {Γ : Type*} [Group Γ] {d : ℕ} {a : Fin d → Γ}
    (ha : Group.IsMalcevBasis a) (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ)
    (Inv : Fin d → MvPolynomial (Fin d) ℚ)
    (hP : ∀ x y : Fin d → ℤ, ∀ i,
      (ha.coords (Group.malcevProd a x * Group.malcevProd a y) i : ℚ) =
        MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun j ↦ (y j : ℚ))) (P i))
    (hInv : ∀ x : Fin d → ℤ, ∀ i,
      (ha.coords (Group.malcevProd a x)⁻¹ i : ℚ) =
        MvPolynomial.eval (fun j ↦ (x j : ℚ)) (Inv i)) :
    ∀ (m : ℕ) (x : Fin (m + 1) × Fin d → ℤ) (i : Fin d),
      MvPolynomial.eval (fun p ↦ (x p : ℚ)) (iterRightCommPoly P Inv m i) =
        (ha.coords (iterRightComm m (fun r ↦ Group.malcevProd a (fun j ↦ x (r, j)))) i : ℚ)
  | 0, x, i => by simp [iterRightComm, iterRightCommPoly]
  | m + 1, x, i => by
    let w : Γ := iterRightComm m (fun r ↦ Group.malcevProd a (fun j ↦ x (r.castSucc, j)))
    let y : Γ := Group.malcevProd a (fun j ↦ x (Fin.last (m + 1), j))
    have hw := iterRightCommPoly_int_eval ha P Inv hP hInv m (fun p ↦ x (p.1.castSucc, p.2))
    have htop := hP (ha.coords (w * y)) (ha.coords (w⁻¹ * y⁻¹)) i
    rw [ha.malcevProd_coords, ha.malcevProd_coords] at htop
    rw [iterRightComm, commutatorElement_def,
      show (w * y) * w⁻¹ * y⁻¹ = (w * y) * (w⁻¹ * y⁻¹) from mul_assoc _ _ _, htop]
    simp only [iterRightCommPoly, mvEval_aeval]
    refine mvEval_congr (P i) (funext fun q ↦ ?_)
    cases q with
    | inl j =>
      have h1 := hP (ha.coords w) (fun k ↦ x (Fin.last (m + 1), k)) j
      rw [ha.malcevProd_coords] at h1; simp only [Sum.elim_inl]; rw [mvEval_aeval, h1]
      exact mvEval_congr (P j) (funext fun t ↦ by
        cases t with
        | inl k =>
          simp only [Sum.elim_inl, MvPolynomial.eval_rename]
          simpa [w, Function.comp_def] using hw k
        | inr k => simp)
    | inr j =>
      have h2 := hP (ha.coords w⁻¹) (ha.coords y⁻¹) j
      rw [ha.malcevProd_coords, ha.malcevProd_coords] at h2
      simp only [Sum.elim_inr]; rw [mvEval_aeval, h2]
      exact mvEval_congr (P j) (funext fun t ↦ by
        cases t with
        | inl k =>
          have hwi := hInv (ha.coords w) k; rw [ha.malcevProd_coords] at hwi
          simp only [Sum.elim_inl]; rw [mvEval_aeval, hwi]
          exact mvEval_congr (Inv k) (funext fun l ↦ by
            simp only [MvPolynomial.eval_rename]; simpa [w, Function.comp_def] using hw l)
        | inr k =>
          simp only [Sum.elim_inr]; rw [mvEval_aeval, hInv _ k]
          exact mvEval_congr (Inv k) (funext fun _ ↦ by simp))

@[instance_reducible]
private noncomputable def hallGroupOfMalcev {Γ : Type*} [Group Γ] {d : ℕ} {a : Fin d → Γ}
    (ha : Group.IsMalcevBasis a) (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ)
    (Inv : Fin d → MvPolynomial (Fin d) ℚ)
    (hP : ∀ x y : Fin d → ℤ, ∀ i,
      (ha.coords (Group.malcevProd a x * Group.malcevProd a y) i : ℚ) =
        MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun j ↦ (y j : ℚ))) (P i))
    (hInv : ∀ x : Fin d → ℤ, ∀ i,
      (ha.coords (Group.malcevProd a x)⁻¹ i : ℚ) =
        MvPolynomial.eval (fun j ↦ (x j : ℚ)) (Inv i)) :
    Group (HallCarrier d) where
  mul := hallMulPt P
  one := ⟨0⟩
  inv := hallInvPt Inv
  mul_assoc u v w := by
    ext i; change (hallMulPt P (hallMulPt P u v) w).coord.ofLp i =
      (hallMulPt P u (hallMulPt P v w)).coord.ofLp i
    dsimp only [hallMulPt]
    let f : (Fin d ⊕ Fin d) ⊕ Fin d → ℝ := Sum.elim
      (Sum.elim (fun j ↦ u.coord.ofLp j) (fun j ↦ v.coord.ofLp j)) (fun j ↦ w.coord.ofLp j)
    let pL := MvPolynomial.aeval (Sum.elim
      (fun j ↦ MvPolynomial.rename Sum.inl (P j)) (fun j ↦ MvPolynomial.X (Sum.inr j))) (P i)
    let pR : MvPolynomial ((Fin d ⊕ Fin d) ⊕ Fin d) ℚ :=
      MvPolynomial.aeval (Sum.elim (fun j ↦ MvPolynomial.X (Sum.inl (Sum.inl j)))
        (fun j ↦ MvPolynomial.aeval (Sum.elim (fun k ↦ MvPolynomial.X (Sum.inl (Sum.inr k)))
          (fun k ↦ MvPolynomial.X (Sum.inr k))) (P j))) (P i)
    rw [show MvPolynomial.eval₂ (algebraMap ℚ ℝ) _ (P i) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) f pL
        from by
      dsimp only [pL]; rw [mvEval₂_aeval]; exact mvEval₂_congr (P i) (funext fun s ↦ by
        cases s <;> simp [MvPolynomial.eval₂_rename, f, Function.comp_def]),
      show MvPolynomial.eval₂ (algebraMap ℚ ℝ) _ (P i) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) f pR
        from by
      dsimp only [pR]; rw [mvEval₂_aeval]; exact mvEval₂_congr (P i) (funext fun s ↦ by
        cases s with
        | inl j => simp [f]
        | inr j => simp only [Sum.elim_inr, mvEval₂_aeval]
                   exact mvEval₂_congr (P j) (funext fun t ↦ by cases t <;> simp [f]))]
    refine mvPolynomial_eval_real_congr (fun xyz ↦ ?_) f
    let x := fun j ↦ xyz (Sum.inl (Sum.inl j))
    let y := fun j ↦ xyz (Sum.inl (Sum.inr j))
    let z := fun j ↦ xyz (Sum.inr j)
    have hIntL : MvPolynomial.eval (fun s ↦ (xyz s : ℚ)) pL =
        (ha.coords ((Group.malcevProd a x * Group.malcevProd a y) *
          Group.malcevProd a z) i : ℚ) := by
      have h1 := hP (ha.coords (Group.malcevProd a x * Group.malcevProd a y)) z i
      rw [ha.malcevProd_coords] at h1; rw [h1]; dsimp only [pL]; rw [mvEval_aeval]
      exact mvEval_congr (P i) (funext fun s ↦ by
        cases s with
        | inl j => simp only [Sum.elim_inl, MvPolynomial.eval_rename, hP x y j]
                   exact mvEval_congr (P j) (funext fun t ↦ by cases t <;> simp [x, y])
        | inr j => simp [z])
    have hIntR : MvPolynomial.eval (fun s ↦ (xyz s : ℚ)) pR =
        (ha.coords (Group.malcevProd a x *
          (Group.malcevProd a y * Group.malcevProd a z)) i : ℚ) := by
      have h1 := hP x (ha.coords (Group.malcevProd a y * Group.malcevProd a z)) i
      rw [ha.malcevProd_coords] at h1; rw [h1]; dsimp only [pR]; rw [mvEval_aeval]
      exact mvEval_congr (P i) (funext fun s ↦ by
        cases s with
        | inl j => simp [x]
        | inr j => simp only [Sum.elim_inr, mvEval_aeval, hP y z j]
                   exact mvEval_congr (P j) (funext fun t ↦ by cases t <;> simp [y, z]))
    rw [hIntL, hIntR, mul_assoc]
  one_mul u := by
    ext i; change (hallMulPt P ⟨0⟩ u).coord.ofLp i = u.coord.ofLp i; dsimp only [hallMulPt]
    let pL : MvPolynomial (Fin d) ℚ :=
      MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) MvPolynomial.X) (P i)
    rw [show MvPolynomial.eval₂ (algebraMap ℚ ℝ) _ (P i) =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ u.coord.ofLp j) pL from by
      dsimp only [pL]; rw [mvEval₂_aeval]
      exact mvEval₂_congr (P i) (funext fun s ↦ by cases s <;> simp),
      show u.coord.ofLp i = MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ u.coord.ofLp j)
        (MvPolynomial.X i) by simp]
    refine mvPolynomial_eval_real_congr (fun x ↦ ?_) _
    dsimp only [pL]; rw [mvEval_aeval, MvPolynomial.eval_X]
    have h0 := hP 0 x i; rw [Group.malcevProd_zero_right, one_mul, ha.coords_malcevProd] at h0
    exact (mvEval_congr (P i) (funext fun s ↦ by cases s <;> simp)).trans h0.symm
  mul_one u := by
    ext i; change (hallMulPt P u ⟨0⟩).coord.ofLp i = u.coord.ofLp i; dsimp only [hallMulPt]
    let pL : MvPolynomial (Fin d) ℚ :=
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ 0)) (P i)
    rw [show MvPolynomial.eval₂ (algebraMap ℚ ℝ) _ (P i) =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ u.coord.ofLp j) pL from by
      dsimp only [pL]; rw [mvEval₂_aeval]
      exact mvEval₂_congr (P i) (funext fun s ↦ by cases s <;> simp),
      show u.coord.ofLp i = MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ u.coord.ofLp j)
        (MvPolynomial.X i) by simp]
    refine mvPolynomial_eval_real_congr (fun x ↦ ?_) _
    dsimp only [pL]; rw [mvEval_aeval, MvPolynomial.eval_X]
    have h0 := hP x 0 i; rw [Group.malcevProd_zero_right, mul_one, ha.coords_malcevProd] at h0
    exact (mvEval_congr (P i) (funext fun s ↦ by cases s <;> simp)).trans h0.symm
  inv_mul_cancel u := by
    ext i; change (hallMulPt P (hallInvPt Inv u) u).coord.ofLp i = (0 : ℝ)
    dsimp only [hallMulPt, hallInvPt]
    let pL := MvPolynomial.aeval (Sum.elim Inv MvPolynomial.X) (P i)
    rw [show MvPolynomial.eval₂ (algebraMap ℚ ℝ) _ (P i) =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ u.coord.ofLp j) pL from by
      dsimp only [pL]; rw [mvEval₂_aeval]
      exact mvEval₂_congr (P i) (funext fun s ↦ by cases s <;> simp),
      show (0 : ℝ) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ u.coord.ofLp j) 0 by simp]
    refine mvPolynomial_eval_real_congr (fun x ↦ ?_) _
    dsimp only [pL]; rw [mvEval_aeval, map_zero]
    have h0 := hP (ha.coords (Group.malcevProd a x)⁻¹) x i
    rw [ha.malcevProd_coords, inv_mul_cancel, ha.coords_one, Pi.zero_apply, Int.cast_zero] at h0
    exact (mvEval_congr (P i) (funext fun s ↦ by
      cases s with | inl j => simp [hInv x j] | inr j => simp)).trans h0.symm

private lemma hall_lieGroup_of_poly {d : ℕ} (G : Group (HallCarrier d))
    (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ) (Inv : Fin d → MvPolynomial (Fin d) ℚ)
    (hmul : ∀ u v : HallCarrier d, u * v = hallMulPt P u v)
    (hinv : ∀ u : HallCarrier d, u⁻¹ = hallInvPt Inv u) :
    let _ : IsManifold (𝓡 d) ∞ (HallCarrier d) :=
      (hallHomeo d).isOpenEmbedding.isManifold_singleton
    LieGroup (𝓡 d) ∞ (HallCarrier d) := by
  let _ : IsManifold (𝓡 d) ∞ (HallCarrier d) := (hallHomeo d).isOpenEmbedding.isManifold_singleton
  have hmul_smooth : ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      hallHomeo d (((hallHomeo d).symm xy.1) * ((hallHomeo d).symm xy.2))) := by
    rw [show (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        hallHomeo d (((hallHomeo d).symm xy.1) * ((hallHomeo d).symm xy.2))) =
        fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i ↦
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (Sum.elim (fun j ↦ xy.1.ofLp j) (fun j ↦ xy.2.ofLp j)) (P i) from by
      ext xy : 1; rw [hmul]; rfl]
    exact PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval_prod (P i))
  have hinv_smooth : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
      hallHomeo d ((hallHomeo d).symm x)⁻¹) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ hallHomeo d ((hallHomeo d).symm x)⁻¹) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun i ↦
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun j ↦ x.ofLp j) (Inv i) from by
      ext x : 1; rw [hinv]; rfl]
    exact PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval_real (Inv i))
  have hchart : ContMDiff (𝓡 d) (𝓡 d) ∞ (hallHomeo d) :=
    contMDiff_isOpenEmbedding (I := 𝓡 d) (hallHomeo d).isOpenEmbedding
  have hchart_symm : ContMDiff (𝓡 d) (𝓡 d) ∞ (hallHomeo d).symm :=
    ((contMDiffOn_isOpenEmbedding_symm (I := 𝓡 d)
      (hallHomeo d).isOpenEmbedding).comp_contMDiff contMDiff_id fun p ↦
        (hallHomeo d).surjective p).congr fun p ↦ ((hallHomeo d).injective (by
      change hallHomeo d (((hallHomeo d).isOpenEmbedding.toOpenPartialHomeomorph
        (hallHomeo d)).symm p) = hallHomeo d ((hallHomeo d).symm p)
      rw [Homeomorph.apply_symm_apply]
      exact (hallHomeo d).isOpenEmbedding.toOpenPartialHomeomorph_right_inv _
        ((hallHomeo d).surjective p))).symm
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have hm : ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
        (fun xy : HallCarrier d × HallCarrier d ↦
          (hallHomeo d).symm (hallHomeo d (xy.1 * xy.2))) := by
      have hpair : ContMDiff ((𝓡 d).prod (𝓡 d))
          𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ∞
          (fun xy : HallCarrier d × HallCarrier d ↦ (hallHomeo d xy.1, hallHomeo d xy.2)) := by
        rw [contMDiff_prod_module_iff]; exact ⟨hchart.comp contMDiff_fst, hchart.comp contMDiff_snd⟩
      refine hchart_symm.comp ?_
      rw [show (fun xy : HallCarrier d × HallCarrier d ↦ hallHomeo d (xy.1 * xy.2)) =
          (fun pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            hallHomeo d (((hallHomeo d).symm pq.1) * ((hallHomeo d).symm pq.2))) ∘
            fun xy : HallCarrier d × HallCarrier d ↦ (hallHomeo d xy.1, hallHomeo d xy.2) from by
        ext xy : 1; simp]
      exact hmul_smooth.contMDiff.comp hpair
    simpa using hm
  · have hi : ContMDiff (𝓡 d) (𝓡 d) ∞
        (fun x : HallCarrier d ↦ (hallHomeo d).symm (hallHomeo d x⁻¹)) := by
      refine hchart_symm.comp ?_
      rw [show (fun x : HallCarrier d ↦ hallHomeo d x⁻¹) =
          (fun p : EuclideanSpace ℝ (Fin d) ↦ hallHomeo d ((hallHomeo d).symm p)⁻¹) ∘
            hallHomeo d from by ext x : 1; simp]
      exact hinv_smooth.contMDiff.comp hchart
    simpa using hi

private lemma hall_isNilpotent_of_poly {Γ : Type*} [Group Γ] [Group.IsNilpotent Γ] {d : ℕ}
    {a : Fin d → Γ} (ha : Group.IsMalcevBasis a)
    (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ) (Inv : Fin d → MvPolynomial (Fin d) ℚ)
    (hP : ∀ x y : Fin d → ℤ, ∀ i,
      (ha.coords (Group.malcevProd a x * Group.malcevProd a y) i : ℚ) =
        MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun j ↦ (y j : ℚ))) (P i))
    (hInv : ∀ x : Fin d → ℤ, ∀ i,
      (ha.coords (Group.malcevProd a x)⁻¹ i : ℚ) =
        MvPolynomial.eval (fun j ↦ (x j : ℚ)) (Inv i))
    (G : Group (HallCarrier d))
    (hmul : ∀ x y : HallCarrier d, x * y = hallMulPt P x y)
    (hinv : ∀ x : HallCarrier d, x⁻¹ = hallInvPt Inv x)
    (hone : (1 : HallCarrier d) = ⟨0⟩) :
    Group.IsNilpotent (HallCarrier d) := by
  obtain ⟨s, hs⟩ := Group.IsNilpotent.nilpotent Γ
  have hdesc : ∀ (m : ℕ), m ≤ s → ∀ f : Fin (m + 1) → Γ,
      f 0 ∈ Subgroup.upperCentralSeries Γ s →
        iterRightComm m f ∈ Subgroup.upperCentralSeries Γ (s - m) := by
    intro m; induction m with
    | zero => intro _ f hf; simpa [iterRightComm] using hf
    | succ m ihm =>
      intro hm f hf
      have hprev := ihm (Nat.le_of_succ_le hm) (fun j ↦ f j.castSucc) hf
      rw [show s - m = (s - (m + 1)) + 1 by omega] at hprev
      exact Subgroup.mem_upperCentralSeries_succ_iff.mp hprev (f (Fin.last (m + 1)))
  have hcommPoly_eval := iterRightCommPoly_real_eval P Inv G hmul hinv
  have hcommPoly_int := iterRightCommPoly_int_eval ha P Inv hP hInv
  have hcomm_one : ∀ u : Fin (s + 1) → HallCarrier d, iterRightComm s u = 1 := by
    intro u; rw [hone]; ext i; rw [hcommPoly_eval s u i]; change _ = (0 : ℝ)
    rw [show (0 : ℝ) = MvPolynomial.eval₂ (algebraMap ℚ ℝ)
      (fun p : Fin (s + 1) × Fin d ↦ (u p.1).coord.ofLp p.2) 0 by simp]
    refine mvPolynomial_eval_real_congr (fun x ↦ ?_) _
    rw [map_zero, hcommPoly_int s x i]
    have hmem := hdesc s le_rfl (fun r ↦ Group.malcevProd a (fun j ↦ x (r, j)))
      (hs ▸ Subgroup.mem_top _)
    rw [Nat.sub_self, Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hmem
    rw [hmem, ha.coords_one, Pi.zero_apply, Int.cast_zero]
  have hmem_ucs : ∀ (k n : ℕ), k + n = s → ∀ f : Fin (n + 1) → HallCarrier d,
      iterRightComm n f ∈ Subgroup.upperCentralSeries (HallCarrier d) k := by
    intro k; induction k with
    | zero =>
      intro n hn f; obtain rfl : n = s := by omega
      rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot]; exact hcomm_one f
    | succ k ih =>
      intro n hn f; rw [Subgroup.mem_upperCentralSeries_succ_iff]; intro y
      have hsnoc : ⁅iterRightComm n f, y⁆ =
          iterRightComm (n + 1) (Fin.snoc (α := fun _ ↦ HallCarrier d) f y) := by
        rw [iterRightComm]
        have hcast : (fun j : Fin (n + 1) ↦
            Fin.snoc (α := fun _ ↦ HallCarrier d) f y j.castSucc) = f := by ext j; simp
        rw [hcast, Fin.snoc_last]
      rw [hsnoc]; exact ih (n + 1) (by omega) (Fin.snoc (α := fun _ ↦ HallCarrier d) f y)
  exact ⟨s, eq_top_iff.mpr fun u _ ↦ hmem_ucs s 0 (add_zero s) (fun _ ↦ u)⟩

/-- **Hall Polynomial Mal'cev Completion Existence** (proved under standard Lean axioms): every
finitely generated torsion-free nilpotent group $\Gamma$ embeds isomorphically onto a uniform
lattice $N$ inside a connected, simply connected, nilpotent, Hausdorff, second-countable smooth real
Lie group $G$ modeled on $\mathbb{R}^{h(\Gamma)}$. -/
theorem exists_malcevCompletion_of_fg_isNilpotent_isMulTorsionFree
    (Γ : Type*) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] [IsMulTorsionFree Γ] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G)
      (_ : SecondCountableTopology G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (Group.hirschLength Γ))) G)
      (_ : LieGroup (𝓡 (Group.hirschLength Γ)) ∞ G)
      (_ : ConnectedSpace G) (_ : SimplyConnectedSpace G) (_ : Group.IsNilpotent G)
      (N : Subgroup G) (_ : (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N)),
        Nonempty (Γ ≃* N) := by
  classical
  let d := Group.hirschLength Γ
  obtain ⟨a, ha⟩ := Group.exists_isMalcevBasis_hirschLength_of_fg_isNilpotent_isMulTorsionFree Γ
  obtain ⟨P, hP⟩ := ha.exists_mvPolynomial_mul
  obtain ⟨Q, hQ⟩ := ha.exists_mvPolynomial_zpow
  let Inv : Fin d → MvPolynomial (Fin d) ℚ := fun i ↦
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ -1)) (Q i)
  have hInv : ∀ (x : Fin d → ℤ) (i : Fin d),
      (ha.coords ((Group.malcevProd a x)⁻¹) i : ℚ) =
        MvPolynomial.eval (fun j ↦ (x j : ℚ)) (Inv i) := fun x i ↦ by
    have h := hQ x (-1) i; rw [zpow_neg_one] at h; rw [h]; dsimp only [Inv]; rw [mvEval_aeval]
    exact mvEval_congr (Q i) (funext fun s ↦ by cases s <;> simp)
  let hallGroup : Group (HallCarrier d) := hallGroupOfMalcev ha P Inv hP hInv
  let _ : Group (HallCarrier d) := hallGroup
  have hHall_t2 : T2Space (HallCarrier d) := (hallHomeo d).symm.t2Space
  have hHall_sc : SecondCountableTopology (HallCarrier d) :=
    (hallHomeo d).isInducing.secondCountableTopology
  have hHall_conn : ConnectedSpace (HallCarrier d) :=
    (hallHomeo d).connectedSpace_iff.mpr inferInstance
  have hHall_simply : SimplyConnectedSpace (HallCarrier d) := by
    have : ContractibleSpace (EuclideanSpace ℝ (Fin d)) :=
      (contractible_iff_id_nullhomotopic _).mpr ⟨0, ⟨{
        toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2, continuous_toFun := by fun_prop
        map_zero_left := fun _ ↦ by simp, map_one_left := fun _ ↦ by simp }⟩⟩
    exact (hallHomeo d).toHomotopyEquiv.simplyConnectedSpace
  let _ : IsManifold (𝓡 d) ∞ (HallCarrier d) :=
    (hallHomeo d).isOpenEmbedding.isManifold_singleton
  have hHall_lie : LieGroup (𝓡 d) ∞ (HallCarrier d) :=
    hall_lieGroup_of_poly hallGroup P Inv (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  let _ : LieGroup (𝓡 d) ∞ (HallCarrier d) := hHall_lie
  let _ : IsTopologicalGroup (HallCarrier d) :=
    { continuous_mul := hHall_lie.contMDiff_mul.continuous
      continuous_inv := hHall_lie.contMDiff_inv.continuous }
  have hHall_nilp : Group.IsNilpotent (HallCarrier d) :=
    hall_isNilpotent_of_poly ha P Inv hP hInv hallGroup (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl
  let ι : Γ →* HallCarrier d :=
    { toFun := fun g ↦ ⟨WithLp.toLp 2 fun i ↦ (ha.coords g i : ℝ)⟩
      map_one' := by change _ = (⟨0⟩ : HallCarrier d); ext i; simp
      map_mul' := fun g₁ g₂ ↦ by
        ext i; change _ = (hallMulPt P _ _).coord.ofLp i; dsimp only [hallMulPt]
        have h1 := hP (ha.coords g₁) (ha.coords g₂) i
        rw [ha.malcevProd_coords, ha.malcevProd_coords] at h1
        have h2 := eval₂_rat_real_eq (P i)
          (Sum.elim (fun j ↦ (ha.coords g₁ j : ℚ)) (fun j ↦ (ha.coords g₂ j : ℚ)))
        have hsum : (fun s : Fin d ⊕ Fin d ↦
            ((Sum.elim (fun j ↦ (ha.coords g₁ j : ℚ))
              (fun j ↦ (ha.coords g₂ j : ℚ)) s : ℚ) : ℝ)) =
            Sum.elim (fun j ↦ (ha.coords g₁ j : ℝ)) (fun j ↦ (ha.coords g₂ j : ℝ)) := by
          ext s; cases s <;> simp
        rw [hsum, ← h1] at h2; exact h2.symm.trans (by norm_cast) }
  have hι_inj : Function.Injective ι := fun g₁ g₂ h ↦ by
    have hc : ha.coords g₁ = ha.coords g₂ := by
      ext i; exact Int.cast_injective (α := ℝ) (congrArg (fun u : HallCarrier d ↦ u.coord.ofLp i) h)
    rw [← ha.malcevProd_coords g₁, ← ha.malcevProd_coords g₂, hc]
  let N : Subgroup (HallCarrier d) := ι.range
  have hN_int : ∀ u : HallCarrier d, u ∈ N ↔ ∀ i : Fin d, ∃ k : ℤ, u.coord.ofLp i = k := by
    intro u; refine ⟨fun ⟨g, hg⟩ i ↦ ⟨ha.coords g i, hg ▸ rfl⟩, fun hu ↦ ?_⟩
    choose k hk using hu; exact ⟨Group.malcevProd a k, by ext i; simp [ι, hk i]⟩
  have hN_disc : DiscreteTopology N := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    let U : Set (HallCarrier d) := (hallHomeo d) ⁻¹' Metric.ball 0 (1 / 2 : ℝ)
    have hU : IsOpen (Subtype.val ⁻¹' U : Set N) :=
      (Metric.isOpen_ball.preimage (hallHomeo d).continuous).preimage continuous_subtypeVal
    suffices hEq : ({1} : Set N) = Subtype.val ⁻¹' U from hEq ▸ hU
    ext ⟨u, huN⟩; simp only [Set.mem_singleton_iff, Set.mem_preimage]
    refine ⟨fun h1 ↦ ?_, fun huU ↦ ?_⟩
    · cases h1; change dist (hallHomeo d ⟨0⟩) 0 < (1 / 2 : ℝ); simp [hallHomeo, hallEquiv]
    · choose k hk using (hN_int u).mp huN
      have hk0 : ∀ i : Fin d, k i = 0 := fun i ↦ by
        have hi : |(k i : ℝ)| < 1 := by
          rw [← hk i]
          exact ((PiLp.norm_apply_le u.coord i).trans_lt
            (by simpa [U, hallHomeo, hallEquiv] using huU)).trans (by norm_num)
        exact Int.abs_lt_one_iff.mp (by exact_mod_cast hi)
      apply Subtype.ext; change u = ⟨0⟩; ext i; simp [hk i, hk0 i]
  have hshift_real : ∀ (r : Fin d) (k : ℤ) (u : HallCarrier d),
      (∀ j : Fin d, j < r → (u * ι (a r ^ k)).coord.ofLp j = u.coord.ofLp j) ∧
        (u * ι (a r ^ k)).coord.ofLp r = u.coord.ofLp r + k := by
    intro r k u
    have hmul_poly : ∀ j : Fin d,
        (u * ι (a r ^ k)).coord.ofLp j =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i ↦ u.coord.ofLp i)
            (MvPolynomial.aeval (Sum.elim MvPolynomial.X
              (fun i ↦ MvPolynomial.C (ha.coords (a r ^ k) i : ℚ))) (P j)) := fun j ↦ by
      change (hallMulPt P u (ι (a r ^ k))).coord.ofLp j = _
      dsimp only [hallMulPt]; rw [mvEval₂_aeval]
      exact mvEval₂_congr (P j) (funext fun s ↦ by
        cases s with
        | inl i => simp
        | inr i => simp only [Sum.elim_inr, MvPolynomial.eval₂_C]; rfl)
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [hmul_poly j, show u.coord.ofLp j = MvPolynomial.eval₂ (algebraMap ℚ ℝ)
        (fun i ↦ u.coord.ofLp i) (MvPolynomial.X j) by simp]
      refine mvPolynomial_eval_real_congr (fun x ↦ ?_) _
      rw [mvEval_aeval, MvPolynomial.eval_X]
      have hp := hP x (ha.coords (a r ^ k)) j
      rw [ha.malcevProd_coords, (malcev_right_shift_coords ha r k x).1 j hj] at hp
      exact (mvEval_congr (P j) (funext fun s ↦ by cases s <;> simp)).trans hp.symm
    · rw [hmul_poly r, show u.coord.ofLp r + (k : ℝ) = MvPolynomial.eval₂ (algebraMap ℚ ℝ)
        (fun i ↦ u.coord.ofLp i) (MvPolynomial.X r + MvPolynomial.C (k : ℚ)) by
        rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]; norm_cast]
      refine mvPolynomial_eval_real_congr (fun x ↦ ?_) _
      rw [mvEval_aeval, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
      have hp := hP x (ha.coords (a r ^ k)) r
      rw [ha.malcevProd_coords, (malcev_right_shift_coords ha r k x).2, Int.cast_add] at hp
      exact (mvEval_congr (P r) (funext fun s ↦ by cases s <;> simp)).trans hp.symm
  have hfund : ∀ (m : ℕ), m ≤ d → ∀ u : HallCarrier d,
      ∃ γ ∈ N, ∀ j : Fin d, j.val < m → (u * γ).coord.ofLp j ∈ Set.Icc (0 : ℝ) 1 := by
    intro m hm; induction m with
    | zero => intro u; exact ⟨1, one_mem N, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ m ih =>
      intro u; obtain ⟨γ₀, hγ₀, hmem₀⟩ := ih (Nat.le_of_succ_le hm) u
      let r : Fin d := ⟨m, hm⟩; let k : ℤ := -⌊(u * γ₀).coord.ofLp r⌋
      refine ⟨γ₀ * ι (a r ^ k), mul_mem hγ₀ ⟨a r ^ k, rfl⟩, fun j hj ↦ ?_⟩; rw [← mul_assoc]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
      · rw [(hshift_real r k (u * γ₀)).1 j (Fin.lt_def.mpr hlt)]; exact hmem₀ j hlt
      · have hjr : j = r := Fin.ext heq; subst hjr; rw [(hshift_real r k (u * γ₀)).2]
        dsimp only [k]; push_cast
        exact ⟨by linarith [Int.floor_le ((u * γ₀).coord.ofLp r)],
          by linarith [Int.lt_floor_add_one ((u * γ₀).coord.ofLp r)]⟩
  have hN_cocompact : N.IsCocompact := by
    let cube := WithLp.toLp 2 '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
    have hK : IsCompact ((hallHomeo d).symm '' cube) :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)).image
        (hallHomeo d).symm.continuous
    refine Subgroup.IsCocompact.of_isCompact_mul_eq_univ hK (Set.eq_univ_iff_forall.mpr fun u ↦ ?_)
    obtain ⟨γ, hγN, hγ_cube⟩ := hfund d le_rfl u
    refine Set.mem_mul.mpr ⟨u * γ, ?_, γ⁻¹, inv_mem hγN, mul_inv_cancel_right u γ⟩
    exact ⟨(u * γ).coord, ⟨(u * γ).coord.ofLp, fun i _ ↦ hγ_cube i i.isLt, rfl⟩, rfl⟩
  let _ : _root_.PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N :=
    { toIsCocompact := hN_cocompact, discreteTopology := hN_disc }
  exact ⟨HallCarrier d, hallGroup, hallTopologicalSpace d, hHall_t2, hHall_sc,
    hallChartedSpace d, hHall_lie, hHall_conn, hHall_simply, hHall_nilp, N, inferInstance,
    ⟨MonoidHom.ofInjective hι_inj⟩⟩

end LieGroup
