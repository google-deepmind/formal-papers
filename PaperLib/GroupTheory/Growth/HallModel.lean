module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.GroupTheory.Growth.MalcevBasis
public import PaperLib.GroupTheory.Growth.MalcevPowerPoly
public import PaperLib.GroupTheory.Growth.MalcevPoly
public import PaperLib.GroupTheory.Growth.WeightedPoly

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Hall Polynomial Group Models on Malcev Coordinates

Using `exists_malcevSystem` and `exists_hallPoly`, this module builds `HallGroup G r`:
the multiplication polynomials `polyMul`, inversion polynomials `polyInv`, univariate power
polynomials `powPoly g`, and top-weighted-degree Carnot polynomials `carnotPoly` and
`carnotInvPoly` for every finitely generated torsion-free nilpotent group $G$ of class at most $r$.

## References

* P. Hall, *The Edmonton Notes on Nilpotent Groups*, Queen Mary College Mathematics Notes, 1957.
* A. I. Mal'cev, "On a class of homogeneous spaces", *Izv. Akad. Nauk SSSR Ser. Mat.* **13**
  (1949), 9–32.
-/

public section

open scoped commutatorElement

namespace PaperLib.GroupTheory.Growth

section HallModelPackaging

/-- Full Hall polynomial model on a torsion-free nilpotent group `G` of class at most `r`:
a `MalcevBasis G r` equipped with rational multiplication polynomials `polyMul`, inversion
polynomials `polyInv`, univariate power polynomials `powPoly g` for every `g : G`, and the
top-weighted-degree Carnot polynomials `carnotPoly`, `carnotInvPoly`. -/
structure HallGroup (G : Type*) [Group G] (r : ℕ) where
  /-- Underlying Malcev coordinate system on `G`. -/
  sys : MalcevBasis G r
  /-- Rational multiplication polynomials in Malcev coordinates. -/
  polyMul : Fin sys.dim → MvPolynomial (Fin sys.dim ⊕ Fin sys.dim) ℚ
  polyMul_wdeg : ∀ l, HasWeightedDeg (Sum.elim sys.wt sys.wt) (sys.wt l) (polyMul l)
  polyMul_lower_tri : ∀ l : Fin sys.dim,
    ∀ mon ∈ (polyMul l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)).support,
      (∀ i : Fin sys.dim, 0 < mon (Sum.inl i) → i < l) ∧
      (∀ j : Fin sys.dim, 0 < mon (Sum.inr j) → j < l) ∧
      (∃ i : Fin sys.dim, 0 < mon (Sum.inl i)) ∧
      (∃ j : Fin sys.dim, 0 < mon (Sum.inr j))
  polyMul_eval : ∀ x y : Fin sys.dim → ℤ, ∀ l : Fin sys.dim,
    MvPolynomial.eval (Sum.elim (fun i ↦ (x i : ℚ)) (fun j ↦ (y j : ℚ))) (polyMul l) =
      (sys.evalProd.symm (sys.evalProd x * sys.evalProd y) l : ℚ)
  /-- Rational inversion polynomials in Malcev coordinates. -/
  polyInv : Fin sys.dim → MvPolynomial (Fin sys.dim) ℚ
  polyInv_wdeg : ∀ l, HasWeightedDeg sys.wt (sys.wt l) (polyInv l)
  polyInv_lower_tri : ∀ l : Fin sys.dim,
    ∀ mon ∈ (polyInv l + MvPolynomial.X l).support, ∀ i : Fin sys.dim, 0 < mon i → i < l
  polyInv_eval : ∀ x : Fin sys.dim → ℤ, ∀ l : Fin sys.dim,
    MvPolynomial.eval (fun i ↦ (x i : ℚ)) (polyInv l) =
      (sys.evalProd.symm (sys.evalProd x)⁻¹ l : ℚ)
  /-- Univariate rational polynomials interpolating the Malcev coordinates of integer powers
  `g ^ z`. -/
  powPoly : G → Fin sys.dim → Polynomial ℚ
  powPoly_deg : ∀ g l, (powPoly g l).natDegree ≤ sys.wt l
  powPoly_eval : ∀ (g : G) (z : ℤ) (l : Fin sys.dim),
    (powPoly g l).eval (z : ℚ) = (sys.evalProd.symm (g ^ z) l : ℚ)

/-- Graded Carnot multiplication polynomials (top weighted-degree part of `polyMul`). -/
@[expose]
noncomputable def HallGroup.carnotPoly {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (l : Fin M.sys.dim) : MvPolynomial (Fin M.sys.dim ⊕ Fin M.sys.dim) ℚ :=
  topWeightedPart (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l) (M.polyMul l)

/-- Definitional equation for `HallGroup.carnotPoly`. -/
lemma HallGroup.carnotPoly_def {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (l : Fin M.sys.dim) :
    M.carnotPoly l = topWeightedPart (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l) (M.polyMul l) :=
  rfl

/-- Graded Carnot inversion polynomials (top weighted-degree part of `polyInv`). -/
@[expose]
noncomputable def HallGroup.carnotInvPoly {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (l : Fin M.sys.dim) : MvPolynomial (Fin M.sys.dim) ℚ :=
  topWeightedPart M.sys.wt (M.sys.wt l) (M.polyInv l)

/-- Definitional equation for `HallGroup.carnotInvPoly`. -/
lemma HallGroup.carnotInvPoly_def {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (l : Fin M.sys.dim) :
    M.carnotInvPoly l = topWeightedPart M.sys.wt (M.sys.wt l) (M.polyInv l) :=
  rfl

/-- Evaluating any power polynomial at `0` gives `0` (since `g ^ (0 : ℤ) = 1`). -/
@[simp] lemma HallGroup.powPoly_eval_zero {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (g : G) (l : Fin M.sys.dim) : (M.powPoly g l).eval 0 = 0 := by
  have h0 := M.powPoly_eval g 0 l
  have h1 : M.sys.evalProd.symm 1 = 0 := by
    apply M.sys.evalProd.injective
    rw [Equiv.apply_symm_apply, M.sys.evalProd_eq, evalOrdered_zero]
  simpa [h1] using h0

private lemma eval_aeval_eq {σ τ : Type*} (x : τ → ℚ) (f : σ → MvPolynomial τ ℚ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval x (f s)) p := by
  rw [MvPolynomial.map_aeval]
  have hcomp :
      (MvPolynomial.eval x).comp (algebraMap ℚ (MvPolynomial τ ℚ)) = RingHom.id ℚ := by
    ext q
    simp [MvPolynomial.algebraMap_eq]
  rw [hcomp]
  rfl

/-- Every finitely generated torsion-free nilpotent group of class at most `r` admits a
`HallGroup G r`. -/
theorem exists_hallModel {G : Type*} [Group G] [Group.FG G]
    {r : ℕ} (hr : (⊤ : Subgroup G).lowerCentralSeries r = ⊥)
    (htf : IsMulTorsionFree G) :
    Nonempty (HallGroup G r) := by
  classical
  obtain ⟨sys⟩ := exists_malcevSystem hr htf
  have hmul_eq (x y : Fin sys.dim → ℤ) :
      evalOrdered sys.gen (sys.evalProd.symm (sys.evalProd x * sys.evalProd y)) =
        evalOrdered sys.gen x * evalOrdered sys.gen y := by
    rw [← sys.evalProd_eq, Equiv.apply_symm_apply, sys.evalProd_eq, sys.evalProd_eq]
  have hinv_eq (x : Fin sys.dim → ℤ) :
      evalOrdered sys.gen (sys.evalProd.symm (sys.evalProd x)⁻¹) =
        (evalOrdered sys.gen x)⁻¹ := by
    rw [← sys.evalProd_eq, Equiv.apply_symm_apply, sys.evalProd_eq]
  let T : TailMalcev G sys.dim :=
    { gen := sys.gen
      wt := sys.wt
      wt_pos := sys.wt_pos
      wt_mono := sys.wt_mono
      eval_inj := fun x y h ↦ sys.evalProd.injective <| by
        rw [sys.evalProd_eq, sys.evalProd_eq]
        exact h
      mul_closed := fun x y ↦
        ⟨sys.evalProd.symm (sys.evalProd x * sys.evalProd y), hmul_eq x y⟩
      inv_closed := fun x ↦ ⟨sys.evalProd.symm (sys.evalProd x)⁻¹, hinv_eq x⟩
      tail_mul_closed := fun k x y z hx hy hz i hi ↦ by
        have hzeq : z = sys.evalProd.symm (sys.evalProd x * sys.evalProd y) := by
          apply sys.evalProd.injective
          rw [Equiv.apply_symm_apply, sys.evalProd_eq, sys.evalProd_eq, sys.evalProd_eq]
          exact hz
        rw [hzeq]
        exact sys.tail_mul_closed k x y hx hy i hi
      tail_inv_closed := fun k x z hx hz i hi ↦ by
        have hzeq : z = sys.evalProd.symm (sys.evalProd x)⁻¹ := by
          apply sys.evalProd.injective
          rw [Equiv.apply_symm_apply, sys.evalProd_eq, sys.evalProd_eq]
          exact hz
        rw [hzeq]
        exact sys.tail_inv_closed k x hx i hi
      comm_support := fun i j ↦ ⟨sys.evalProd.symm ⁅sys.gen i, sys.gen j⁆,
        (sys.evalProd_eq _).symm.trans (Equiv.apply_symm_apply _ _),
        fun l hl ↦ sys.comm_support i j l hl⟩ }
  obtain ⟨H⟩ := exists_hallPoly T
  have hP_eval (x y : Fin sys.dim → ℤ) (l : Fin sys.dim) :
      MvPolynomial.eval (Sum.elim (fun i ↦ (x i : ℚ)) (fun j ↦ (y j : ℚ))) (H.P l) =
        (sys.evalProd.symm (sys.evalProd x * sys.evalProd y) l : ℚ) :=
    H.eval_mul x y (sys.evalProd.symm (sys.evalProd x * sys.evalProd y)) (hmul_eq x y) l
  -- Build `polyInv` inductively on `k ≤ sys.dim`.
  have hinv_build : ∀ k ≤ sys.dim, ∃ I : Fin sys.dim → MvPolynomial (Fin sys.dim) ℚ,
      (∀ l : Fin sys.dim, l.val < k → HasWeightedDeg sys.wt (sys.wt l) (I l)) ∧
      (∀ l : Fin sys.dim, l.val < k →
        ∀ mon ∈ (I l + MvPolynomial.X l).support, ∀ i : Fin sys.dim, 0 < mon i → i < l) ∧
      (∀ l : Fin sys.dim, l.val < k → ∀ x : Fin sys.dim → ℤ,
        MvPolynomial.eval (fun i ↦ (x i : ℚ)) (I l) =
          (sys.evalProd.symm (sys.evalProd x)⁻¹ l : ℚ)) := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨I', hI'deg, hI'supp, hI'eval⟩ := ih (Nat.le_of_succ_le hk)
      let l₀ : Fin sys.dim := ⟨k, hk⟩
      set Q := H.P l₀ - MvPolynomial.X (Sum.inl l₀) - MvPolynomial.X (Sum.inr l₀)
      let subQ : MvPolynomial (Fin sys.dim) ℚ :=
        MvPolynomial.aeval (Sum.elim MvPolynomial.X I') Q
      let I_l₀ : MvPolynomial (Fin sys.dim) ℚ := -MvPolynomial.X l₀ - subQ
      have hsubQ_deg : HasWeightedDeg sys.wt (sys.wt l₀) subQ := by
        have hQdeg : HasWeightedDeg (Sum.elim sys.wt sys.wt) (sys.wt l₀) Q :=
          hasWeightedDeg_sub (hasWeightedDeg_sub (H.wdeg l₀) (hasWeightedDeg_X _ _))
            (hasWeightedDeg_X _ _)
        dsimp only [subQ]
        rw [MvPolynomial.as_sum Q, map_sum]
        refine hasWeightedDeg_sum _ _ fun mon hmon ↦ ?_
        obtain ⟨_, hright, _, _⟩ := H.lower_tri l₀ mon hmon
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        have hprod_deg : HasWeightedDeg sys.wt (monoWeight (Sum.elim sys.wt sys.wt) mon)
            (mon.prod fun s e ↦ Sum.elim MvPolynomial.X I' s ^ e) := by
          rw [Finsupp.prod, monoWeight_def, Finsupp.sum]
          refine hasWeightedDeg_prod _ _ _ fun s hs ↦ ?_
          have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
          cases s with
          | inl i => exact hasWeightedDeg_pow (hasWeightedDeg_X sys.wt i) (mon (Sum.inl i))
          | inr j => exact hasWeightedDeg_pow (hI'deg j (hright j hspos)) (mon (Sum.inr j))
        have hmul := hasWeightedDeg_mul (hasWeightedDeg_C sys.wt 0 (Q.coeff mon)) hprod_deg
        rw [zero_add] at hmul
        exact hmul.mono (hQdeg mon hmon)
      have hIl₀_deg : HasWeightedDeg sys.wt (sys.wt l₀) I_l₀ :=
        hasWeightedDeg_sub (hasWeightedDeg_neg (hasWeightedDeg_X sys.wt l₀)) hsubQ_deg
      have hIl₀_supp : ∀ mon ∈ (I_l₀ + MvPolynomial.X l₀).support,
          ∀ i : Fin sys.dim, 0 < mon i → i < l₀ := by
        have hadd : I_l₀ + MvPolynomial.X l₀ = -subQ := by dsimp only [I_l₀]; ring
        rw [hadd]
        refine support_subset_of_eval_indep {i : Fin sys.dim | i < l₀} (-subQ) fun v ↦ ?_
        rw [map_neg, map_neg]; congr 1
        dsimp only [subQ]
        rw [eval_aeval_eq, eval_aeval_eq]
        rw [MvPolynomial.as_sum Q, map_sum, map_sum]
        refine Finset.sum_congr rfl fun mon hmon ↦ ?_
        obtain ⟨hleft, hright, _, _⟩ := H.lower_tri l₀ mon hmon
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
        congr 1; rw [Finsupp.prod, Finsupp.prod]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
        cases s with
        | inl i => simp [hleft i hspos]
        | inr j =>
          have hjl : j < l₀ := hright j hspos
          simp only [Sum.elim_inr]
          congr 1
          have hRj_eq : MvPolynomial.eval (fun i ↦ (v i : ℚ)) (I' j + MvPolynomial.X j) =
              MvPolynomial.eval (fun i ↦ if i ∈ {i : Fin sys.dim | i < l₀} then (v i : ℚ) else 0)
                (I' j + MvPolynomial.X j) := by
            set Rj := I' j + MvPolynomial.X j
            rw [MvPolynomial.as_sum Rj, map_sum, map_sum]
            refine Finset.sum_congr rfl fun m' hm' ↦ ?_
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
            congr 1; rw [Finsupp.prod, Finsupp.prod]
            refine Finset.prod_congr rfl fun a ha ↦ ?_
            have haj : a < j :=
              hI'supp j hjl m' hm' a (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
            simp [haj.trans hjl]
          simp only [map_add, MvPolynomial.eval_X, Set.mem_ofPred_eq,
            ite_eq_left_iff.mpr fun h ↦ (h hjl).elim] at hRj_eq ⊢
          linarith
      have hIl₀_eval (x : Fin sys.dim → ℤ) :
          MvPolynomial.eval (fun i ↦ (x i : ℚ)) I_l₀ =
            (sys.evalProd.symm (sys.evalProd x)⁻¹ l₀ : ℚ) := by
        set y := sys.evalProd.symm (sys.evalProd x)⁻¹
        have h1 : sys.evalProd x * sys.evalProd y = 1 := by
          dsimp only [y]; rw [Equiv.apply_symm_apply, mul_inv_cancel]
        have hsymm1 : sys.evalProd.symm 1 = 0 := by
          apply sys.evalProd.injective
          rw [Equiv.apply_symm_apply, sys.evalProd_eq, evalOrdered_zero]
        have hP0 := hP_eval x y l₀
        rw [h1, hsymm1] at hP0
        have hQ_eq : MvPolynomial.eval (fun i ↦ (x i : ℚ)) subQ =
            MvPolynomial.eval (Sum.elim (fun i ↦ (x i : ℚ)) (fun j ↦ (y j : ℚ))) Q := by
          dsimp only [subQ]
          rw [eval_aeval_eq]
          rw [MvPolynomial.as_sum Q, map_sum, map_sum]
          refine Finset.sum_congr rfl fun mon hmon ↦ ?_
          obtain ⟨_, hright, _, _⟩ := H.lower_tri l₀ mon hmon
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
          congr 1; rw [Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun s hs ↦ ?_
          have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
          cases s with
          | inl i => simp
          | inr j => simp only [Sum.elim_inr]; rw [hI'eval j (hright j hspos) x]
        have hQ_val : MvPolynomial.eval (Sum.elim (fun i ↦ (x i : ℚ)) (fun j ↦ (y j : ℚ))) Q =
            0 - (x l₀ : ℚ) - (y l₀ : ℚ) := by
          simp only [Q, map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, hP0,
            Pi.zero_apply, Int.cast_zero]
        dsimp only [I_l₀]
        rw [map_sub, map_neg, MvPolynomial.eval_X, hQ_eq, hQ_val]
        ring
      refine ⟨Function.update I' l₀ I_l₀, ?_, ?_, ?_⟩
      · intro l hlk
        by_cases hll : l = l₀
        · subst hll; simp [hIl₀_deg]
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simp [Function.update_of_ne hll, hI'deg l hlk']
      · intro l hlk
        by_cases hll : l = l₀
        · subst hll; simpa [Function.update_self] using hIl₀_supp
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simpa [Function.update_of_ne hll] using hI'supp l hlk'
      · intro l hlk x
        by_cases hll : l = l₀
        · subst hll; simp [hIl₀_eval]
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simp [Function.update_of_ne hll, hI'eval l hlk']
  obtain ⟨polyInv, hIdeg, hIsupp, hIeval⟩ := hinv_build sys.dim le_rfl
  -- Build `powPoly g` for any `g : G`.
  have hpow_ex (g : G) : ∃ q : Fin sys.dim → Polynomial ℚ,
      (∀ l, (q l).natDegree ≤ sys.wt l) ∧
      (∀ (z : ℤ) (l : Fin sys.dim), (q l).eval (z : ℚ) = (sys.evalProd.symm (g ^ z) l : ℚ)) := by
    let v : Fin sys.dim → ℤ := sys.evalProd.symm g
    have hq_build : ∀ k ≤ sys.dim, ∃ q : Fin sys.dim → Polynomial ℚ,
        (∀ l : Fin sys.dim, l.val < k → (q l).natDegree ≤ sys.wt l) ∧
        (∀ l : Fin sys.dim, l.val < k → ∀ n : ℕ,
          (q l).eval (n : ℚ) = (sys.evalProd.symm (g ^ (n : ℤ)) l : ℚ)) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨q', hq'deg, hq'nat⟩ := ih (Nat.le_of_succ_le hk)
        let l₀ : Fin sys.dim := ⟨k, hk⟩
        set Q := H.P l₀ - MvPolynomial.X (Sum.inl l₀) - MvPolynomial.X (Sum.inr l₀)
        let subQ : Polynomial ℚ :=
          Polynomial.C (v l₀ : ℚ) +
            MvPolynomial.eval₂Hom Polynomial.C
              (Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ))) Q
        have hsubQ_eval (n : ℕ) :
            subQ.eval (n : ℚ) =
              (sys.evalProd.symm (g ^ ((n + 1 : ℕ) : ℤ)) l₀ : ℚ) -
                (sys.evalProd.symm (g ^ (n : ℤ)) l₀ : ℚ) := by
          have hmul : g ^ ((n + 1 : ℕ) : ℤ) = g ^ (n : ℤ) * g := by
            push_cast; rw [zpow_add, zpow_one]
          have hP := hP_eval (sys.evalProd.symm (g ^ (n : ℤ))) v l₀
          have hv : sys.evalProd v = g := Equiv.apply_symm_apply _ _
          rw [Equiv.apply_symm_apply, hv, ← hmul] at hP
          have hQev : MvPolynomial.eval
              (Sum.elim (fun i ↦ (sys.evalProd.symm (g ^ (n : ℤ)) i : ℚ))
                (fun i ↦ (v i : ℚ))) Q =
              (sys.evalProd.symm (g ^ ((n + 1 : ℕ) : ℤ)) l₀ : ℚ) -
                (sys.evalProd.symm (g ^ (n : ℤ)) l₀ : ℚ) - (v l₀ : ℚ) := by
            simp only [Q, map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, hP]
          have h2 : (MvPolynomial.eval₂Hom Polynomial.C
              (Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ))) Q).eval (n : ℚ) =
              MvPolynomial.eval
                (Sum.elim (fun i ↦ (sys.evalProd.symm (g ^ (n : ℤ)) i : ℚ))
                  (fun i ↦ (v i : ℚ))) Q := by
            rw [MvPolynomial.as_sum Q, map_sum, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
            refine Finset.sum_congr rfl fun mon hmon ↦ ?_
            obtain ⟨hleft, _, _, _⟩ := H.lower_tri l₀ mon hmon
            rw [Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom,
              MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial,
              Polynomial.eval_mul, Polynomial.eval_C]
            congr 1
            rw [Finsupp.prod, Finsupp.prod, ← Polynomial.coe_evalRingHom,
              map_prod (Polynomial.evalRingHom (n : ℚ))]
            refine Finset.prod_congr rfl fun s hs ↦ ?_
            have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
            cases s with
            | inl i =>
              simp only [Sum.elim_inl, Polynomial.coe_evalRingHom, Polynomial.eval_pow]
              rw [hq'nat i (hleft i hspos) n]
            | inr i =>
              simp only [Sum.elim_inr, Polynomial.coe_evalRingHom, Polynomial.eval_pow,
                Polynomial.eval_C]
          dsimp only [subQ]
          rw [Polynomial.eval_add, Polynomial.eval_C, h2, hQev]; ring
        let r₀ : Polynomial ℚ :=
          ∑ d ∈ Finset.range (subQ.natDegree + 1), Polynomial.C (subQ.coeff d) * antiPowPoly d
        have hr₀_eval0 : r₀.eval 0 = 0 := by
          dsimp only [r₀]; rw [← Polynomial.coe_evalRingHom, map_sum]
          exact Finset.sum_eq_zero fun d _ ↦ by
            simp [Polynomial.coe_evalRingHom, antiPowPoly_eval_zero]
        have hr₀_diff (t : ℚ) : r₀.eval (t + 1) - r₀.eval t = subQ.eval t := by
          dsimp only [r₀]
          rw [← Polynomial.coe_evalRingHom, map_sum, ← Polynomial.coe_evalRingHom, map_sum,
            ← Finset.sum_sub_distrib]
          conv_rhs => rw [Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub,
            antiPowPoly_eval_succ_sub]
        have hr₀_nat (n : ℕ) : r₀.eval (n : ℚ) = (sys.evalProd.symm (g ^ (n : ℤ)) l₀ : ℚ) := by
          induction n with
          | zero =>
            have h1 : sys.evalProd.symm 1 = 0 := by
              apply sys.evalProd.injective
              rw [Equiv.apply_symm_apply, sys.evalProd_eq, evalOrdered_zero]
            simp [hr₀_eval0, h1]
          | succ n ihn =>
            have hd := hr₀_diff (n : ℚ)
            rw [ihn, hsubQ_eval n] at hd
            rw [Nat.cast_add, Nat.cast_one]; linarith
        have hsubQ_deg : subQ.natDegree ≤ sys.wt l₀ - 1 := by
          have hQdeg : HasWeightedDeg (Sum.elim sys.wt sys.wt) (sys.wt l₀) Q :=
            hasWeightedDeg_sub (hasWeightedDeg_sub (H.wdeg l₀) (hasWeightedDeg_X _ _))
              (hasWeightedDeg_X _ _)
          have hsubQ_eq : subQ = Polynomial.C (v l₀ : ℚ) +
              ∑ mon ∈ Q.support, Polynomial.C (Q.coeff mon) *
                (mon.prod fun s e ↦ Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ e) := by
            dsimp only [subQ]; rfl
          rw [hsubQ_eq]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
          · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun mon hmon ↦ ?_
            obtain ⟨hleft, _, _, j₀, hj₀⟩ := H.lower_tri l₀ mon hmon
            have hterm : (Polynomial.C (Q.coeff mon) *
                (mon.prod fun s e ↦ Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ e)).natDegree ≤
                ∑ s ∈ mon.support,
                  (Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ mon s).natDegree :=
              (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_prod_le _ _)
            have hbound : ∀ s ∈ mon.support,
                (Sum.elim q' (fun i ↦ Polynomial.C (v i : ℚ)) s ^ mon s).natDegree ≤
                  if s = Sum.inr j₀ then 0 else mon s * Sum.elim sys.wt sys.wt s := by
              intro s hs
              have hspos : 0 < mon s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
              cases s with
              | inr i =>
                have h0 : (Polynomial.C (v i : ℚ) ^ mon (Sum.inr i)).natDegree = 0 := by
                  rw [← Polynomial.C_pow]; exact Polynomial.natDegree_C _
                simp only [Sum.elim_inr, h0]
                exact Nat.zero_le _
              | inl i =>
                simp only [Sum.elim_inl, reduceCtorEq, ↓reduceIte]
                exact (Polynomial.natDegree_pow_le).trans
                  (Nat.mul_le_mul_left _ (hq'deg i (hleft i hspos)))
            have hs0 : Sum.inr j₀ ∈ mon.support :=
              Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hj₀)
            have hsum_le := Finset.sum_le_sum hbound
            have htotal : monoWeight (Sum.elim sys.wt sys.wt) mon =
                mon (Sum.inr j₀) * sys.wt j₀ +
                  ∑ s ∈ mon.support.erase (Sum.inr j₀), mon s * Sum.elim sys.wt sys.wt s := by
              simp only [monoWeight_def, Finsupp.sum]
              rw [← Finset.add_sum_erase _ _ hs0]; simp
            have hlhs : (∑ s ∈ mon.support,
                (if s = Sum.inr j₀ then 0 else mon s * Sum.elim sys.wt sys.wt s)) =
                ∑ s ∈ mon.support.erase (Sum.inr j₀), mon s * Sum.elim sys.wt sys.wt s := by
              rw [← Finset.add_sum_erase _ _ hs0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
                zero_add]
              exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1]
            have hge1 : 1 ≤ mon (Sum.inr j₀) * sys.wt j₀ :=
              Nat.mul_pos hj₀ (sys.wt_pos j₀)
            have hwmon := hQdeg mon hmon
            omega
        have hr₀_deg : r₀.natDegree ≤ sys.wt l₀ := by
          dsimp only [r₀]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
          have hd_le : d ≤ subQ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          have h1 :=
            (Polynomial.natDegree_C_mul_le (subQ.coeff d) (antiPowPoly d)).trans
              (antiPowPoly_natDegree_le d)
          have hpos := sys.wt_pos l₀
          omega
        refine ⟨Function.update q' l₀ r₀, ?_, ?_⟩
        · intro l hlk
          by_cases hll : l = l₀
          · subst hll; simp [hr₀_deg]
          · have hlk' : l.val < k := by
              have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
            simp [Function.update_of_ne hll, hq'deg l hlk']
        · intro l hlk n
          by_cases hll : l = l₀
          · subst hll; simp [hr₀_nat]
          · have hlk' : l.val < k := by
              have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
            simp [Function.update_of_ne hll, hq'nat l hlk']
    obtain ⟨q, hq_deg, hq_nat⟩ := hq_build sys.dim le_rfl
    have hq_int (l : Fin sys.dim) (z : ℤ) : ∃ a : ℤ, (q l).eval (z : ℚ) = (a : ℚ) :=
      poly_int_of_nat_eval (q l)
        (fun n ↦ ⟨sys.evalProd.symm (g ^ (n : ℤ)) l, hq_nat l l.isLt n⟩) z
    choose qInt hqInt using hq_int
    have hq_add (z₁ z₂ : ℤ) (l : Fin sys.dim) :
        (q l).eval ((z₁ + z₂ : ℤ) : ℚ) =
          MvPolynomial.eval
            (Sum.elim (fun i ↦ (q i).eval (z₁ : ℚ)) (fun i ↦ (q i).eval (z₂ : ℚ))) (H.P l) := by
      let pL : MvPolynomial (Fin 2) ℚ :=
        (q l).eval₂ MvPolynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1)
      let pR : MvPolynomial (Fin 2) ℚ :=
        MvPolynomial.aeval (Sum.elim (fun i ↦ (q i).eval₂ MvPolynomial.C (MvPolynomial.X 0))
          (fun i ↦ (q i).eval₂ MvPolynomial.C (MvPolynomial.X 1))) (H.P l)
      have hp_eq : pL = pR := by
        refine mvPoly_eq_of_nat_eval fun ab ↦ ?_
        have hevL : MvPolynomial.eval (fun i : Fin 2 ↦ (ab i : ℚ)) pL =
            (q l).eval (((ab 0 + ab 1 : ℕ) : ℚ)) := by
          dsimp only [pL]
          rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
          exact Finset.sum_congr rfl fun d _ ↦ by simp
        have hevR : MvPolynomial.eval (fun i : Fin 2 ↦ (ab i : ℚ)) pR =
            MvPolynomial.eval
              (Sum.elim (fun i ↦ (q i).eval (ab 0 : ℚ))
                (fun i ↦ (q i).eval (ab 1 : ℚ))) (H.P l) := by
          dsimp only [pR]
          rw [eval_aeval_eq]
          congr 2; funext s; cases s with
          | inl i =>
            simp only [Sum.elim_inl]
            rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
            exact Finset.sum_congr rfl fun d _ ↦ by simp
          | inr i =>
            simp only [Sum.elim_inr]
            rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
            exact Finset.sum_congr rfl fun d _ ↦ by simp
        rw [hevL, hevR, hq_nat l l.isLt (ab 0 + ab 1)]
        have hPl := hP_eval (sys.evalProd.symm (g ^ (ab 0 : ℤ)))
          (sys.evalProd.symm (g ^ (ab 1 : ℤ))) l
        simp only [Equiv.apply_symm_apply, ← zpow_add] at hPl
        push_cast at hPl ⊢
        rw [← hPl]; congr 2; funext s; cases s with
        | inl i => simp [hq_nat i i.isLt (ab 0)]
        | inr i => simp [hq_nat i i.isLt (ab 1)]
      have hval := congrArg (MvPolynomial.eval ![((z₁ : ℚ)), ((z₂ : ℚ))]) hp_eq
      have hevL : MvPolynomial.eval ![((z₁ : ℚ)), ((z₂ : ℚ))] pL =
          (q l).eval ((z₁ + z₂ : ℤ) : ℚ) := by
        dsimp only [pL]
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        exact Finset.sum_congr rfl fun d _ ↦ by simp
      have hevR : MvPolynomial.eval ![((z₁ : ℚ)), ((z₂ : ℚ))] pR =
          MvPolynomial.eval
            (Sum.elim (fun i ↦ (q i).eval (z₁ : ℚ)) (fun i ↦ (q i).eval (z₂ : ℚ))) (H.P l) := by
        dsimp only [pR]
        rw [eval_aeval_eq]
        congr 2; funext s; cases s with
        | inl i =>
          simp only [Sum.elim_inl]
          rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
          exact Finset.sum_congr rfl fun d _ ↦ by simp
        | inr i =>
          simp only [Sum.elim_inr]
          rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
          exact Finset.sum_congr rfl fun d _ ↦ by simp
      rw [hevL, hevR] at hval; exact hval
    refine ⟨q, fun l ↦ hq_deg l l.isLt, fun z l ↦ ?_⟩
    cases z with
    | ofNat n => exact hq_nat l l.isLt n
    | negSucc n =>
      set k : ℕ := n + 1
      have hpos_eq : (fun i ↦ qInt i (k : ℤ)) = sys.evalProd.symm (g ^ (k : ℤ)) := by
        funext i
        exact Int.cast_injective (by rw [← hqInt i k]; exact hq_nat i i.isLt k)
      have hmul1 :
          sys.evalProd (fun i ↦ qInt i (-(k : ℤ))) * sys.evalProd (fun i ↦ qInt i (k : ℤ)) = 1 := by
        apply sys.evalProd.symm.injective
        have hsymm1 : sys.evalProd.symm 1 = 0 := by
          apply sys.evalProd.injective
          rw [Equiv.apply_symm_apply, sys.evalProd_eq, evalOrdered_zero]
        rw [hsymm1]
        funext i
        have hPl := hP_eval (fun j ↦ qInt j (-(k : ℤ))) (fun j ↦ qInt j (k : ℤ)) i
        have hadd := hq_add (-(k : ℤ)) (k : ℤ) i
        simp only [neg_add_cancel, Int.cast_zero] at hadd
        have harg : Sum.elim (fun j ↦ (q j).eval (((-(k : ℤ) : ℤ) : ℚ)))
            (fun j ↦ (q j).eval (((k : ℤ) : ℤ) : ℚ)) =
            Sum.elim (fun j ↦ (qInt j (-(k : ℤ)) : ℚ)) (fun j ↦ (qInt j (k : ℤ) : ℚ)) := by
          funext s; cases s with
          | inl j => exact hqInt j (-(k : ℤ))
          | inr j => exact hqInt j (k : ℤ)
        rw [harg, hPl] at hadd
        have h0 : (q i).eval 0 = 0 := by
          simpa [hsymm1] using hq_nat i i.isLt 0
        rw [h0] at hadd
        exact Int.cast_injective hadd.symm
      rw [hpos_eq, Equiv.apply_symm_apply] at hmul1
      have hneg_eq : (fun i ↦ qInt i (-(k : ℤ))) = sys.evalProd.symm (g ^ (-(k : ℤ))) := by
        apply sys.evalProd.injective
        rw [Equiv.apply_symm_apply, zpow_neg]
        exact eq_inv_of_mul_eq_one_left hmul1
      have := hqInt l (-(k : ℤ))
      rw [congrFun hneg_eq l] at this
      simpa [k, Int.negSucc_eq] using this
  choose powPoly hpow_deg hpow_eval using hpow_ex
  exact ⟨{
    sys := sys
    polyMul := H.P
    polyMul_wdeg := H.wdeg
    polyMul_lower_tri := H.lower_tri
    polyMul_eval := hP_eval
    polyInv := polyInv
    polyInv_wdeg := fun l ↦ hIdeg l l.isLt
    polyInv_lower_tri := fun l ↦ hIsupp l l.isLt
    polyInv_eval := fun x l ↦ hIeval l l.isLt x
    powPoly := powPoly
    powPoly_deg := hpow_deg
    powPoly_eval := hpow_eval
  }⟩

end HallModelPackaging

end PaperLib.GroupTheory.Growth
