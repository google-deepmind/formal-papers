module

public import PaperLib.Dynamics.NilfactorGowers.BracketEquidistribution
public import PaperLib.Dynamics.NilfactorGowers.MalcevCoords

/-!
# Malcev Degree Bounds and Unit-Cube Haar Invariance

Degree bounds, continuity, and unit-cube Haar invariance for coordinate Malcev operations:

* `QuotientGroup.bchDegBound`, `QuotientGroup.natDegree_bchPoly_le`, continuity of
  `bchCoord`, `malcevToExp`, `expToMalcev`, `malcevMul`, and `malcevInv`.
* `QuotientGroup.malcevRightFloor`, `QuotientGroup.malcevModInt`: right reduction into
  $[0, 1)^d$ modulo $\mathbb{Z}^d$, preserving `AddCircle.unitCubeMeasure d` under both left
  and right translations via `AddCircle.measurePreserving_lowerTriangularFract`.
-/

@[expose] public section

open MeasureTheory Set Filter AddCircle
open scoped Real ENNReal Topology

namespace QuotientGroup


/-- Explicit degree upper bound for `bchPolyAux c x y m r`, depending only on $d$ and $m$. -/
def bchDegBound (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => d * bchDegBound d m + 1

@[simp] theorem bchDegBound_zero (d : ℕ) : bchDegBound d 0 = 0 := rfl

@[simp] theorem bchDegBound_succ (d m : ℕ) :
    bchDegBound d (m + 1) = d * bchDegBound d m + 1 := rfl

private lemma coeff_finset_sum {ι A : Type*} [CommRing A] (s : Finset ι)
    (f : ι → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

private lemma continuous_sum {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]; exact h1.add h2

private lemma natDegree_adPoly_le {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) {U V : Fin d → Polynomial A} {D₁ D₂ : ℕ}
    (hU : ∀ i : Fin d, (U i).natDegree ≤ D₁) (hV : ∀ j : Fin d, (V j).natDegree ≤ D₂)
    (r : Fin d) : (adPoly c U V r).natDegree ≤ D₁ + D₂ := by
  rw [adPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  have h1 := Polynomial.natDegree_mul_le
    (p := Polynomial.C (algebraMap ℝ A (c i j r)) * U i) (q := V j)
  have h2 := Polynomial.natDegree_mul_le
    (p := Polynomial.C (algebraMap ℝ A (c i j r))) (q := U i)
  have h3 := Polynomial.natDegree_C (algebraMap ℝ A (c i j r))
  have hi := hU i
  have hj := hV j
  dsimp only [Function.comp_apply]
  omega

theorem natDegree_iterAdPoly_le {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) {U V : Fin d → Polynomial A} {D : ℕ}
    (hU : ∀ i : Fin d, (U i).natDegree ≤ D) (hV : ∀ j : Fin d, (V j).natDegree ≤ D) :
    ∀ (k : ℕ) (r : Fin d), (iterAdPoly c U k V r).natDegree ≤ (k + 1) * D
  | 0, r => by simpa using hV r
  | k + 1, r => by
    rw [iterAdPoly_succ]
    refine (natDegree_adPoly_le c hU (natDegree_iterAdPoly_le c hU hV k) r).trans ?_
    ring_nf; omega

theorem natDegree_bchPolyAux_le {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) :
    ∀ (m : ℕ) (r : Fin d), (bchPolyAux c x y m r).natDegree ≤ bchDegBound d m
  | 0, _ => by simp [bchPolyAux_zero]
  | m + 1, r => by
    have ih := natDegree_bchPolyAux_le c x y m
    have ih' (j : Fin d) : ((bchPolyAux c x y m j).derivative).natDegree ≤ bchDegBound d m :=
      (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (ih j))
    rw [bchPolyAux_succ]
    split_ifs with hlt heq
    · have hle : bchDegBound d m ≤ d * bchDegBound d m + 1 := by
        have : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
        nlinarith
      exact (ih r).trans hle
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (natDegree_integratePoly_le _).trans ?_
      rw [bchDegBound_succ]
      refine Nat.add_le_add_right ?_ 1
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (natDegree_iterAdPoly_le c ih ih' k r).trans ?_
      exact Nat.mul_le_mul_right _ (Finset.mem_Ico.mp hk).2
    · simp

theorem natDegree_bchPoly_le {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) (r : Fin d) :
    (bchPoly c x y r).natDegree ≤ bchDegBound d d :=
  natDegree_bchPolyAux_le c x y d r

private lemma continuous_coeff_mul {X : Type*} [TopologicalSpace X]
    {P Q : X → Polynomial ℝ} (hP : ∀ k, Continuous fun x ↦ (P x).coeff k)
    (hQ : ∀ k, Continuous fun x ↦ (Q x).coeff k) (k : ℕ) :
    Continuous fun x ↦ (P x * Q x).coeff k := by
  simp_rw [Polynomial.coeff_mul]
  exact continuous_sum _ fun ij _ ↦ (hP ij.1).mul (hQ ij.2)

private lemma continuous_coeff_adPoly {d : ℕ} {X : Type*} [TopologicalSpace X]
    (c : Fin d → Fin d → Fin d → ℝ) {U V : X → Fin d → Polynomial ℝ}
    (hU : ∀ i k, Continuous fun x ↦ (U x i).coeff k)
    (hV : ∀ j k, Continuous fun x ↦ (V x j).coeff k) (r : Fin d) (k : ℕ) :
    Continuous fun x ↦ (adPoly c (U x) (V x) r).coeff k := by
  simp_rw [adPoly_def, coeff_finset_sum, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc,
    Polynomial.coeff_C_mul]
  exact continuous_sum _ fun i _ ↦ continuous_sum _ fun j _ ↦
    continuous_const.mul (continuous_coeff_mul (hU i) (hV j) k)

private lemma continuous_coeff_iterAdPoly {d : ℕ} {X : Type*} [TopologicalSpace X]
    (c : Fin d → Fin d → Fin d → ℝ) {U V : X → Fin d → Polynomial ℝ}
    (hU : ∀ i k, Continuous fun x ↦ (U x i).coeff k)
    (hV : ∀ j k, Continuous fun x ↦ (V x j).coeff k) :
    ∀ (n : ℕ) (r : Fin d) (k : ℕ), Continuous fun x ↦ (iterAdPoly c (U x) n (V x) r).coeff k
  | 0, r, k => hV r k
  | n + 1, r, k =>
    continuous_coeff_adPoly c hU (continuous_coeff_iterAdPoly c hU hV n) r k

private lemma continuous_coeff_integratePoly {X : Type*} [TopologicalSpace X]
    {P : X → Polynomial ℝ} (hP : ∀ k, Continuous fun x ↦ (P x).coeff k) (k : ℕ) :
    Continuous fun x ↦ (integratePoly (P x)).coeff k := by
  cases k with
  | zero => simp_rw [coeff_integratePoly_zero]; exact continuous_const
  | succ k =>
    simp_rw [coeff_integratePoly_succ, Algebra.algebraMap_self, RingHom.id_apply]
    exact continuous_const.mul (hP k)

private lemma continuous_coeff_bchPolyAux {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    ∀ (m : ℕ) (r : Fin d) (k : ℕ),
      Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (bchPolyAux c p.1 p.2 m r).coeff k
  | 0, _, _ => by
      simp only [bchPolyAux_zero, Pi.zero_apply, Polynomial.coeff_zero]; exact continuous_const
  | m + 1, r, k => by
    have ih := continuous_coeff_bchPolyAux c m
    have ih' (j : Fin d) (k' : ℕ) :
        Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          ((bchPolyAux c p.1 p.2 m j).derivative).coeff k' := by
      simp_rw [Polynomial.coeff_derivative]
      exact (ih j (k' + 1)).mul continuous_const
    simp_rw [bchPolyAux_succ]
    split_ifs with hlt heq
    · exact ih r k
    · simp_rw [Polynomial.coeff_add]
      refine Continuous.add ?_ (continuous_coeff_integratePoly ?_ k)
      · cases k with
        | zero => simp_rw [Polynomial.coeff_C_zero]; exact (continuous_apply r).comp continuous_fst
        | succ k => simp_rw [Polynomial.coeff_C_succ]; exact continuous_const
      · intro k'
        simp_rw [Polynomial.coeff_sub, coeff_finset_sum, Algebra.algebraMap_self,
          RingHom.id_apply, Polynomial.coeff_C_mul]
        refine Continuous.sub ?_ (continuous_sum _ fun j _ ↦
          continuous_const.mul (continuous_coeff_iterAdPoly c ih ih' j r k'))
        cases k' with
        | zero => simp_rw [Polynomial.coeff_C_zero]; exact (continuous_apply r).comp continuous_snd
        | succ k' => simp_rw [Polynomial.coeff_C_succ]; exact continuous_const
    · simp_rw [Polynomial.coeff_zero]; exact continuous_const

/-- Continuity of real coordinate BCH multiplication $(x, y) \mapsto x *_{\mathrm{BCH}} y$. -/
theorem continuous_bchCoord {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ bchCoord c p.1 p.2 := by
  refine continuous_pi fun r ↦ ?_
  have hev (p : (Fin d → ℝ) × (Fin d → ℝ)) :
      bchCoord c p.1 p.2 r =
        ∑ k ∈ Finset.range (bchDegBound d d + 1), (bchPoly c p.1 p.2 r).coeff k := by
    rw [bchCoord_def,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_bchPoly_le c _ _ r))]
    simp
  simp_rw [hev]
  exact continuous_sum _ fun k _ ↦ continuous_coeff_bchPolyAux c d r k

theorem continuous_malcevToExpAux {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    ∀ m : ℕ, Continuous fun t : Fin d → ℝ ↦ malcevToExpAux c t m
  | 0 => continuous_const
  | m + 1 => by
    have ih := continuous_malcevToExpAux c m
    by_cases hm : m < d
    · have hfun : (fun t : Fin d → ℝ ↦ malcevToExpAux c t (m + 1)) =
          fun t ↦ bchCoord c (malcevToExpAux c t m)
            (Pi.single (⟨m, hm⟩ : Fin d) (t ⟨m, hm⟩)) :=
        funext fun t ↦ by rw [malcevToExpAux_succ]; simp [hm]
      rw [hfun]
      have hsingle : Continuous (fun a : Fin d → ℝ ↦
          (Pi.single (⟨m, hm⟩ : Fin d) (a ⟨m, hm⟩) : Fin d → ℝ)) := by
        rw [continuous_pi_iff]
        intro j
        by_cases hj : j = ⟨m, hm⟩
        · subst hj
          exact (continuous_apply (⟨m, hm⟩ : Fin d)).congr fun a ↦
            (Pi.single_eq_same (M := fun _ : Fin d ↦ ℝ) (⟨m, hm⟩ : Fin d) (a ⟨m, hm⟩)).symm
        · exact (continuous_const (y := (0 : ℝ))).congr fun a ↦
            (Pi.single_eq_of_ne (M := fun _ : Fin d ↦ ℝ) hj (a ⟨m, hm⟩)).symm
      exact (continuous_bchCoord c).comp (ih.prodMk hsingle)
    · have hfun : (fun t : Fin d → ℝ ↦ malcevToExpAux c t (m + 1)) =
          fun t ↦ malcevToExpAux c t m :=
        funext fun t ↦ by rw [malcevToExpAux_succ]; simp [hm]
      rwa [hfun]

/-- Continuity of second-kind to first-kind coordinate conversion `malcevToExp c`. -/
theorem continuous_malcevToExp {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    Continuous (malcevToExp c : (Fin d → ℝ) → (Fin d → ℝ)) :=
  continuous_malcevToExpAux c d

theorem continuous_expToMalcevAux {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    ∀ m : ℕ, Continuous fun x : Fin d → ℝ ↦ expToMalcevAux c x m
  | 0 => continuous_const
  | m + 1 => by
    have ih := continuous_expToMalcevAux c m
    refine continuous_pi fun r ↦ ?_
    simp_rw [expToMalcevAux_succ]
    split_ifs with hlt heq
    · exact (continuous_apply r).comp ih
    · exact (continuous_apply r).sub
        ((continuous_apply r).comp ((continuous_malcevToExpAux c m).comp ih))
    · exact continuous_const

/-- Continuity of first-kind to second-kind coordinate conversion `expToMalcev c`. -/
theorem continuous_expToMalcev {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    Continuous (expToMalcev c : (Fin d → ℝ) → (Fin d → ℝ)) :=
  continuous_expToMalcevAux c d

/-- Continuity of second-kind coordinate multiplication `malcevMul c`. -/
theorem continuous_malcevMul {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ malcevMul c p.1 p.2 :=
  (continuous_expToMalcev c).comp <| (continuous_bchCoord c).comp <|
    ((continuous_malcevToExp c).comp continuous_fst).prodMk
      ((continuous_malcevToExp c).comp continuous_snd)

/-- Continuity of second-kind coordinate inversion `malcevInv c`. -/
theorem continuous_malcevInv {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    Continuous (malcevInv c : (Fin d → ℝ) → (Fin d → ℝ)) :=
  (continuous_expToMalcev c).comp (continuous_neg.comp (continuous_malcevToExp c))

/-- Structural recursion computing the right lattice vector $\gamma \in \mathbb{Z}^d$ reducing
$w \in \mathbb{R}^d$ into $[0, 1)^d$ under `malcevMul c`. -/
noncomputable def malcevRightFloorAux {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (w : Fin d → ℝ) : ℕ → (Fin d → ℤ)
  | 0 => 0
  | m + 1 =>
    let prev := malcevRightFloorAux c w m
    fun r ↦ if r.val < m then prev r
      else if r.val = m then -⌊malcevMul c w (fun i ↦ (prev i : ℝ)) r⌋
      else 0

@[simp] theorem malcevRightFloorAux_zero {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (w : Fin d → ℝ) :
    malcevRightFloorAux c w 0 = 0 := rfl

theorem malcevRightFloorAux_succ {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (w : Fin d → ℝ) (m : ℕ) (r : Fin d) :
    malcevRightFloorAux c w (m + 1) r =
      if r.val < m then malcevRightFloorAux c w m r
      else if r.val = m then -⌊malcevMul c w (fun i ↦ (malcevRightFloorAux c w m i : ℝ)) r⌋
      else 0 := rfl

/-- Right lattice reduction vector $\gamma \in \mathbb{Z}^d$ with $w \cdot \gamma \in [0, 1)^d$. -/
noncomputable def malcevRightFloor {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (w : Fin d → ℝ) : Fin d → ℤ :=
  malcevRightFloorAux c w d

/-- Right reduction $\{w\}_{\mathcal{X}} = w \cdot \gamma \in [0, 1)^d$ modulo $\mathbb{Z}^d$. -/
noncomputable def malcevModInt {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (w : Fin d → ℝ) : Fin d → ℝ :=
  malcevMul c w (fun i ↦ (malcevRightFloor c w i : ℝ))

lemma malcevRightFloor_def {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (w : Fin d → ℝ) :
    malcevRightFloor c w = malcevRightFloorAux c w d := rfl

lemma malcevModInt_def {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (w : Fin d → ℝ) :
    malcevModInt c w = malcevMul c w (fun i ↦ (malcevRightFloor c w i : ℝ)) := rfl

theorem malcevRightFloorAux_eq_of_lt {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (w : Fin d → ℝ) :
    ∀ {m n : ℕ} {r : Fin d}, r.val < m → m ≤ n →
      malcevRightFloorAux c w n r = malcevRightFloorAux c w m r
  | m, n, r, hrm, hmn => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp hlt
        simp only [malcevRightFloorAux, lt_of_lt_of_le hrm hmle, ↓reduceIte]
        exact ih hmle

theorem malcevRightFloorAux_eq_zero_of_le {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (w : Fin d → ℝ) :
    ∀ {m : ℕ} {r : Fin d}, m ≤ r.val → malcevRightFloorAux c w m r = 0
  | 0, _, _ => rfl
  | m + 1, r, hmr => by
    simp [malcevRightFloorAux, not_lt.mpr (Nat.le_of_succ_le hmr),
      Nat.ne_of_gt (Nat.lt_of_succ_le hmr)]

theorem malcevRightFloorAux_congr_lt {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) {w₁ w₂ : Fin d → ℝ} :
    ∀ {m : ℕ}, (∀ i : Fin d, i.val < m → w₁ i = w₂ i) →
      malcevRightFloorAux c w₁ m = malcevRightFloorAux c w₂ m
  | 0, _ => rfl
  | m + 1, hw => by
    have hprev := malcevRightFloorAux_congr_lt hstrict (m := m)
      fun i hi ↦ hw i (Nat.lt_succ_of_lt hi)
    ext r
    simp only [malcevRightFloorAux]
    split_ifs with hlt heq
    · exact congrFun hprev r
    · rw [hprev, malcevMul_congr_le hstrict (fun i hi ↦ hw i (by omega)) (fun _ _ ↦ rfl)]
    · rfl

theorem malcevRightFloor_eq_neg_floor {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (w : Fin d → ℝ) (r : Fin d) :
    malcevRightFloor c w r =
      -⌊malcevMul c w (fun i ↦ (malcevRightFloorAux c w r.val i : ℝ)) r⌋ := by
  rw [malcevRightFloor_def, malcevRightFloorAux_eq_of_lt c w (Nat.lt_succ_self r.val) r.isLt]
  simp [malcevRightFloorAux]

theorem malcevModInt_eq_fract {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (w : Fin d → ℝ) (r : Fin d) :
    malcevModInt c w r =
      Int.fract (w r + malcevMul c (truncFin r w)
        (fun i ↦ (malcevRightFloorAux c w r.val i : ℝ)) r) := by
  rw [malcevModInt_def, malcevMul_eq_add_rem hstrict]
  have htr : truncFin r (fun i ↦ (malcevRightFloor c w i : ℝ)) =
      fun i ↦ (malcevRightFloorAux c w r.val i : ℝ) := by
    ext i
    by_cases hi : i.val < r.val
    · rw [truncFin_apply_of_lt hi, malcevRightFloor_def,
        malcevRightFloorAux_eq_of_lt c w hi r.isLt.le]
    · rw [truncFin_apply_of_le (not_lt.mp hi),
        malcevRightFloorAux_eq_zero_of_le c w (not_lt.mp hi), Int.cast_zero]
  rw [htr, malcevRightFloor_eq_neg_floor]
  have hmul : malcevMul c w (fun i ↦ (malcevRightFloorAux c w r.val i : ℝ)) r =
      w r + malcevMul c (truncFin r w) (fun i ↦ (malcevRightFloorAux c w r.val i : ℝ)) r := by
    rw [malcevMul_eq_add_rem hstrict, malcevRightFloorAux_eq_zero_of_le c w le_rfl,
      Int.cast_zero, add_zero]
    congr 1
    exact malcevMul_congr_le hstrict (fun _ _ ↦ rfl) fun i hi ↦ by
      by_cases hilt : i.val < r.val
      · rw [truncFin_apply_of_lt hilt]
      · rw [truncFin_apply_of_le (not_lt.mp hilt),
          malcevRightFloorAux_eq_zero_of_le c w (not_lt.mp hilt), Int.cast_zero]
  rw [hmul, Int.fract, Int.cast_neg]
  ring

theorem malcevModInt_mem_Ico {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (w : Fin d → ℝ) (r : Fin d) :
    0 ≤ malcevModInt c w r ∧ malcevModInt c w r < 1 := by
  rw [malcevModInt_eq_fract hstrict]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma measurable_floor_int : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
      fun ⟨z, hz, h1, h2⟩ ↦ by rwa [Int.floor_eq_iff.mpr ⟨h1, h2⟩]⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ ↦ measurableSet_Ico

private lemma measurable_malcevRightFloorAux {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    ∀ m : ℕ, Measurable fun w : Fin d → ℝ ↦ malcevRightFloorAux c w m
  | 0 => measurable_const
  | m + 1 => by
    have ih := measurable_malcevRightFloorAux c m
    refine Measurable.of_eval fun (r : Fin d) ↦ ?_
    simp only [malcevRightFloorAux]
    split_ifs with hlt heq
    · exact (measurable_pi_apply r).comp ih
    · refine Measurable.neg (measurable_floor_int.comp ?_)
      have hcast : Measurable fun w : Fin d → ℝ ↦
          fun i : Fin d ↦ (malcevRightFloorAux c w m i : ℝ) :=
        Measurable.of_eval fun (i : Fin d) ↦
          measurable_from_top.comp ((measurable_pi_apply i).comp ih)
      exact (measurable_pi_apply r).comp
        ((continuous_malcevMul c).measurable.comp (measurable_id.prodMk hcast))
    · exact measurable_const

theorem measurable_malcevModInt {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    Measurable (malcevModInt c) := by
  have hcast : Measurable fun w : Fin d → ℝ ↦ fun i : Fin d ↦ (malcevRightFloor c w i : ℝ) :=
    Measurable.of_eval fun (i : Fin d) ↦
      measurable_from_top.comp ((measurable_pi_apply i).comp (measurable_malcevRightFloorAux c d))
  exact (continuous_malcevMul c).measurable.comp (measurable_id.prodMk hcast)

/-- Left translation modulo $\mathbb{Z}^d$ preserves `AddCircle.unitCubeMeasure d`. -/
theorem measurePreserving_malcevModInt_left {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (a : Fin d → ℝ) :
    MeasurePreserving (fun t : Fin d → ℝ ↦ malcevModInt c (malcevMul c a t))
      (unitCubeMeasure d) (unitCubeMeasure d) := by
  let H : Fin d → (Fin d → ℝ) → ℝ := fun r t ↦
    a r + malcevMul c (truncFin r a) (truncFin r t) r +
      malcevMul c (truncFin r (malcevMul c a t))
        (fun i ↦ (malcevRightFloorAux c (malcevMul c a t) r.val i : ℝ)) r
  have hH_meas (r : Fin d) : Measurable (H r) := by
    have htr_t : Measurable fun t : Fin d → ℝ ↦ truncFin r t :=
      Measurable.of_eval fun (i : Fin d) ↦ by
        by_cases hi : i.val < r.val
        · simp_rw [truncFin_apply_of_lt hi]; exact measurable_pi_apply i
        · simp_rw [truncFin_apply_of_le (not_lt.mp hi)]; exact measurable_const
    have hmul_at : Measurable fun t : Fin d → ℝ ↦ malcevMul c a t :=
      (continuous_malcevMul c).measurable.comp (measurable_const.prodMk measurable_id)
    have htr_at : Measurable fun t : Fin d → ℝ ↦ truncFin r (malcevMul c a t) :=
      Measurable.of_eval fun (i : Fin d) ↦ by
        by_cases hi : i.val < r.val
        · simp_rw [truncFin_apply_of_lt hi]; exact (measurable_pi_apply i).comp hmul_at
        · simp_rw [truncFin_apply_of_le (not_lt.mp hi)]; exact measurable_const
    have hfl : Measurable fun t : Fin d → ℝ ↦
        fun i : Fin d ↦ (malcevRightFloorAux c (malcevMul c a t) r.val i : ℝ) :=
      Measurable.of_eval fun (i : Fin d) ↦
        measurable_from_top.comp ((measurable_pi_apply i).comp
          ((measurable_malcevRightFloorAux c r.val).comp hmul_at))
    exact (measurable_const.add ((measurable_pi_apply r).comp
      ((continuous_malcevMul c).measurable.comp (measurable_const.prodMk htr_t)))).add
      ((measurable_pi_apply r).comp ((continuous_malcevMul c).measurable.comp (htr_at.prodMk hfl)))
  have hH_dep (r : Fin d) (t₁ t₂ : Fin d → ℝ) (ht : ∀ i : Fin d, i.val < r.val → t₁ i = t₂ i) :
      H r t₁ = H r t₂ := by
    have htr_eq : truncFin r t₁ = truncFin r t₂ := by
      ext i; by_cases hi : i.val < r.val
      · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi, ht i hi]
      · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
    have hmul_lt (i : Fin d) (hi : i.val < r.val) : malcevMul c a t₁ i = malcevMul c a t₂ i :=
      malcevMul_congr_le hstrict (fun _ _ ↦ rfl) fun j hj ↦ ht j (lt_of_le_of_lt hj hi)
    have htr_at : truncFin r (malcevMul c a t₁) = truncFin r (malcevMul c a t₂) := by
      ext i; by_cases hi : i.val < r.val
      · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi, hmul_lt i hi]
      · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
    have hfl_eq : malcevRightFloorAux c (malcevMul c a t₁) r.val =
        malcevRightFloorAux c (malcevMul c a t₂) r.val :=
      malcevRightFloorAux_congr_lt hstrict hmul_lt
    simp only [H, htr_eq, htr_at, hfl_eq]
  have hfun : (fun t : Fin d → ℝ ↦ malcevModInt c (malcevMul c a t)) =
      fun t r ↦ Int.fract (t r + H r t) := by
    ext t r
    rw [malcevModInt_eq_fract hstrict, malcevMul_eq_add_rem hstrict a t r]
    congr 1; dsimp only [H]; ring
  rw [hfun]
  exact measurePreserving_lowerTriangularFract H hH_meas hH_dep

/-- Right translation modulo $\mathbb{Z}^d$ preserves `AddCircle.unitCubeMeasure d`. -/
theorem measurePreserving_malcevModInt_right {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (a : Fin d → ℝ) :
    MeasurePreserving (fun t : Fin d → ℝ ↦ malcevModInt c (malcevMul c t a))
      (unitCubeMeasure d) (unitCubeMeasure d) := by
  let H : Fin d → (Fin d → ℝ) → ℝ := fun r t ↦
    a r + malcevMul c (truncFin r t) (truncFin r a) r +
      malcevMul c (truncFin r (malcevMul c t a))
        (fun i ↦ (malcevRightFloorAux c (malcevMul c t a) r.val i : ℝ)) r
  have hH_meas (r : Fin d) : Measurable (H r) := by
    have htr_t : Measurable fun t : Fin d → ℝ ↦ truncFin r t :=
      Measurable.of_eval fun (i : Fin d) ↦ by
        by_cases hi : i.val < r.val
        · simp_rw [truncFin_apply_of_lt hi]; exact measurable_pi_apply i
        · simp_rw [truncFin_apply_of_le (not_lt.mp hi)]; exact measurable_const
    have hmul_ta : Measurable fun t : Fin d → ℝ ↦ malcevMul c t a :=
      (continuous_malcevMul c).measurable.comp (measurable_id.prodMk measurable_const)
    have htr_ta : Measurable fun t : Fin d → ℝ ↦ truncFin r (malcevMul c t a) :=
      Measurable.of_eval fun (i : Fin d) ↦ by
        by_cases hi : i.val < r.val
        · simp_rw [truncFin_apply_of_lt hi]; exact (measurable_pi_apply i).comp hmul_ta
        · simp_rw [truncFin_apply_of_le (not_lt.mp hi)]; exact measurable_const
    have hfl : Measurable fun t : Fin d → ℝ ↦
        fun i : Fin d ↦ (malcevRightFloorAux c (malcevMul c t a) r.val i : ℝ) :=
      Measurable.of_eval fun (i : Fin d) ↦
        measurable_from_top.comp ((measurable_pi_apply i).comp
          ((measurable_malcevRightFloorAux c r.val).comp hmul_ta))
    exact (measurable_const.add ((measurable_pi_apply r).comp
      ((continuous_malcevMul c).measurable.comp (htr_t.prodMk measurable_const)))).add
      ((measurable_pi_apply r).comp ((continuous_malcevMul c).measurable.comp (htr_ta.prodMk hfl)))
  have hH_dep (r : Fin d) (t₁ t₂ : Fin d → ℝ) (ht : ∀ i : Fin d, i.val < r.val → t₁ i = t₂ i) :
      H r t₁ = H r t₂ := by
    have htr_eq : truncFin r t₁ = truncFin r t₂ := by
      ext i; by_cases hi : i.val < r.val
      · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi, ht i hi]
      · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
    have hmul_lt (i : Fin d) (hi : i.val < r.val) : malcevMul c t₁ a i = malcevMul c t₂ a i :=
      malcevMul_congr_le hstrict (fun j hj ↦ ht j (lt_of_le_of_lt hj hi)) (fun _ _ ↦ rfl)
    have htr_ta : truncFin r (malcevMul c t₁ a) = truncFin r (malcevMul c t₂ a) := by
      ext i; by_cases hi : i.val < r.val
      · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi, hmul_lt i hi]
      · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
    have hfl_eq : malcevRightFloorAux c (malcevMul c t₁ a) r.val =
        malcevRightFloorAux c (malcevMul c t₂ a) r.val :=
      malcevRightFloorAux_congr_lt hstrict hmul_lt
    simp only [H, htr_eq, htr_ta, hfl_eq]
  have hfun : (fun t : Fin d → ℝ ↦ malcevModInt c (malcevMul c t a)) =
      fun t r ↦ Int.fract (t r + H r t) := by
    ext t r
    rw [malcevModInt_eq_fract hstrict, malcevMul_eq_add_rem hstrict t a r]
    congr 1; dsimp only [H]; ring
  rw [hfun]
  exact measurePreserving_lowerTriangularFract H hH_meas hH_dep

/-- Left-translation invariance of `unitCubeMeasure d` integrals of right-$\mathbb{Z}^d$-invariant
observables. -/
theorem integral_unitCubeMeasure_malcevMul_left {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin d → ℝ) → E} (hper : ∀ w (γ : Fin d → ℤ),
      F (malcevMul c w (fun i ↦ (γ i : ℝ))) = F w)
    (hmeas : AEStronglyMeasurable F (unitCubeMeasure d)) (a : Fin d → ℝ) :
    ∫ t, F (malcevMul c a t) ∂unitCubeMeasure d = ∫ t, F t ∂unitCubeMeasure d := by
  have hEq : (fun t ↦ F (malcevMul c a t)) = fun t ↦ F (malcevModInt c (malcevMul c a t)) :=
    funext fun t ↦ (hper (malcevMul c a t) (malcevRightFloor c (malcevMul c a t))).symm
  rw [hEq]
  have hmp := measurePreserving_malcevModInt_left hstrict a
  have hm := integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at hm
  exact hm.symm

/-- Right-translation invariance of `unitCubeMeasure d` integrals of right-$\mathbb{Z}^d$-invariant
observables. -/
theorem integral_unitCubeMeasure_malcevMul_right {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin d → ℝ) → E} (hper : ∀ w (γ : Fin d → ℤ),
      F (malcevMul c w (fun i ↦ (γ i : ℝ))) = F w)
    (hmeas : AEStronglyMeasurable F (unitCubeMeasure d)) (a : Fin d → ℝ) :
    ∫ t, F (malcevMul c t a) ∂unitCubeMeasure d = ∫ t, F t ∂unitCubeMeasure d := by
  have hEq : (fun t ↦ F (malcevMul c t a)) = fun t ↦ F (malcevModInt c (malcevMul c t a)) :=
    funext fun t ↦ (hper (malcevMul c t a) (malcevRightFloor c (malcevMul c t a))).symm
  rw [hEq]
  have hmp := measurePreserving_malcevModInt_right hstrict a
  have hm := integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at hm
  exact hm.symm


end QuotientGroup
