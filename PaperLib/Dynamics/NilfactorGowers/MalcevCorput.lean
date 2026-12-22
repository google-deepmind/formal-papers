module

public import PaperLib.Dynamics.NilfactorGowers.MalcevJoining

/-!
# Van der Corput Lift, Joining Observable, and Horizontal Characters on $G^\square$

Second half of Reduction 2 (built on `MalcevJoining`):

* `QuotientGroup.vdcLeftSeq` & `QuotientGroup.gJoinSeq`: the Van der Corput polynomial sequence
  on $G^\square$, proved to satisfy `IsCoordPolySeq (degJoin deg h2) (cJoin deg h2 c)`.
* `QuotientGroup.FJoin`: the Van der Corput observable on $G^\square$, proved to be
  right-$\mathbb{Z}$-periodic, `Fin.last`-invariant, mean-zero for nonzero vertical frequency, and
  uniformly globally left-Lipschitz.
* `QuotientGroup.joinCharXi`, `QuotientGroup.joinCharM`, `QuotientGroup.joinBilinearB`, and
  `QuotientGroup.exists_const_sum_kJoin_gJoinSeq`: horizontal character decomposition
  $\eta^\square = (\xi, m)$ and exact BCH identity governing Possibility A (bracket polynomials)
  and Possibility B (horizontal characters).
-/

@[expose] public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Topology

namespace QuotientGroup

/-! ### Section 4: Van der Corput Polynomial Sequence $g_h^\square$ -/

/-- Shifted left branch $x_h(n) = \{g(h)\}^{-1} g(n + h) \gamma_h$ of the Van der Corput
pair for shift $h \in \mathbb{Z}$. -/
noncomputable def vdcLeftSeq {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (g : ℤ → Fin d → ℝ) (h : ℤ) (n : ℤ) : Fin d → ℝ :=
  malcevMul c (malcevInv c (malcevModInt c (g h)))
    (malcevMul c (g (n + h)) (fun i ↦ (malcevRightFloor c (g h) i : ℝ)))

/-- Van der Corput polynomial sequence $g_h^\square : \mathbb{Z} \to G^\square$. -/
noncomputable def gJoinSeq {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (g : ℤ → Fin d → ℝ) (h : ℤ) (n : ℤ) :
    Fin (joinQuotDim deg + 1) → ℝ :=
  joinLift deg h2 c (vdcLeftSeq c g h n) (g n)

theorem malcevToExp_eq_self_of_deg_eq_one {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (x : Fin d → ℝ) {r : Fin d} (hr : deg r = 1) :
    malcevToExp c x r = x r := by
  have hchar : IsCoordHorizChar c (Pi.single r (1 : ℤ)) :=
    isCoordHorizChar_of_deg_eq_one hc fun i hi ↦ by
      by_cases h : i = r
      · subst h; exact hr
      · exact absurd (Pi.single_eq_of_ne h 1) hi
  have hsum := sum_mul_malcevToExp_of_isCoordHorizChar hc.strict hchar x
  have heval (v : Fin d → ℝ) :
      ∑ i : Fin d, ((Pi.single r (1 : ℤ) : Fin d → ℤ) i : ℝ) * v i = v r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, heval] using hsum

theorem malcevMul_eq_add_of_deg_eq_one {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (x y : Fin d → ℝ) {r : Fin d} (hr : deg r = 1) :
    malcevMul c x y r = x r + y r := by
  have hchar : IsCoordHorizChar c (Pi.single r (1 : ℤ)) :=
    isCoordHorizChar_of_deg_eq_one hc fun i hi ↦ by
      by_cases h : i = r
      · subst h; exact hr
      · exact absurd (Pi.single_eq_of_ne h 1) hi
  have hsum := sum_mul_malcevMul_of_isCoordHorizChar hc.strict hchar x y
  have heval (v : Fin d → ℝ) :
      ∑ i : Fin d, ((Pi.single r (1 : ℤ) : Fin d → ℤ) i : ℝ) * v i = v r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, heval] using hsum

theorem malcevInv_eq_neg_of_deg_eq_one {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (x : Fin d → ℝ) {r : Fin d} (hr : deg r = 1) :
    malcevInv c x r = -x r := by
  have h := malcevMul_eq_add_of_deg_eq_one hc x (malcevInv c x) hr
  rw [malcevMul_inv_right hc.strict hc.skew, Pi.zero_apply] at h
  linarith

theorem coordPolySeq_deg_one_eq_mul {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (_hc : IsCoordMalcev s d Q deg c)
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g) (hg0 : g 0 = 0)
    {r : Fin d} (hr : deg r = 1) (n : ℤ) :
    g n r = g 1 r * (n : ℝ) := by
  obtain ⟨P, hP_deg, hP_eval⟩ := hg
  have hd1 : (P r).natDegree ≤ 1 := by simpa [hr] using (hP_deg r).2
  have hp : P r = Polynomial.C ((P r).coeff 0) + Polynomial.C ((P r).coeff 1) * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have h0 : (P r).coeff 0 = 0 := by
    have := congrFun (hP_eval 0) r
    rw [hg0, Pi.zero_apply, hp] at this
    simpa using this.symm
  have h1 : g 1 r = (P r).coeff 1 := by
    have := congrFun (hP_eval 1) r
    rw [hp, h0] at this
    simpa using this
  have hn := congrFun (hP_eval n) r
  rw [hp, h0, ← h1] at hn
  simpa using hn

theorem vdcLeftSeq_eq_of_deg_eq_one {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g) (hg0 : g 0 = 0)
    (h n : ℤ) {r : Fin d} (hr : deg r = 1) :
    vdcLeftSeq c g h n r = g n r := by
  rw [vdcLeftSeq, malcevMul_eq_add_of_deg_eq_one hc _ _ hr,
    malcevInv_eq_neg_of_deg_eq_one hc _ hr,
    malcevMul_eq_add_of_deg_eq_one hc _ _ hr,
    malcevModInt_def, malcevMul_eq_add_of_deg_eq_one hc _ _ hr,
    coordPolySeq_deg_one_eq_mul hc hg hg0 hr (n + h),
    coordPolySeq_deg_one_eq_mul hc hg hg0 hr h,
    coordPolySeq_deg_one_eq_mul hc hg hg0 hr n]
  push_cast; ring

theorem projL_gJoinSeq {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {g : ℤ → Fin d → ℝ}
    (hg : IsCoordPolySeq deg c g) (hg0 : g 0 = 0) (h n : ℤ) :
    projL deg h2 c (gJoinSeq deg h2 c g h n) = vdcLeftSeq c g h n :=
  projL_joinLift hc h2 fun r hr ↦ by
    rw [malcevToExp_eq_self_of_deg_eq_one hc _ hr, malcevToExp_eq_self_of_deg_eq_one hc _ hr,
      vdcLeftSeq_eq_of_deg_eq_one hc hg hg0 h n hr]

theorem projR_gJoinSeq {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (g : ℤ → Fin d → ℝ) (h n : ℤ) :
    projR deg h2 c (gJoinSeq deg h2 c g h n) = g n :=
  projR_joinLift hc h2 _ _

private lemma bchCoord_conj_eq_of_lt {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {k : ℕ} {a u : Fin d → ℝ} (hu : ∀ i : Fin d, deg i < k → u i = 0)
    {r : Fin d} (hr : deg r ≤ k) :
    bchCoord c (bchCoord c a u) (-a) r = u r := by
  let w := bchCoord c (bchCoord c a u) (-a)
  have hmono : Monotone deg := hc.2.2.2.2.2.1
  have hw0 : ∀ i : Fin d, deg i < k → w i = 0 := by
    intro i hi
    have hlt : ∀ j : Fin d, j ≤ i → bchCoord c a u j = a j := by
      intro j hj
      have hdj : deg j < k := lt_of_le_of_lt (hmono hj) hi
      rw [bchCoord_congr_le hc.strict (x₂ := a) (y₂ := 0)
        (fun l hl ↦ ⟨rfl, hu l (lt_of_le_of_lt (hmono hl) hdj)⟩), bchCoord_zero_right hc.strict]
    dsimp only [w]
    rw [bchCoord_congr_le hc.strict (x₂ := a) (y₂ := -a) (fun j hj ↦ ⟨hlt j hj, rfl⟩),
      bchCoord_neg_right hc.strict hc.skew]
    rfl
  have hwa : bchCoord c w a = bchCoord c a u := by
    dsimp only [w]
    rw [hc.bchCoord_assoc_real, bchCoord_neg_left hc.strict hc.skew,
      bchCoord_zero_right hc.strict]
  have h1 := bchCoord_eq_add_of_lt_add hc (i := k) (j := 1) (x := w) (y := a) hw0
    (fun i hi ↦ absurd hi (not_lt_of_ge (hc.2.2.2.2.1 i).1)) (r := r) (by omega)
  have h2' := bchCoord_eq_add_of_lt_add hc (i := 1) (j := k) (x := a) (y := u)
    (fun i hi ↦ absurd hi (not_lt_of_ge (hc.2.2.2.2.1 i).1)) hu (r := r) (by omega)
  have hEq := congrFun hwa r
  rw [h1, h2'] at hEq
  linarith

private lemma malcevInv_malcevMul_real {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c) (x y : Fin d → ℝ) :
    malcevInv c (malcevMul c x y) = malcevMul c (malcevInv c y) (malcevInv c x) := by
  calc malcevInv c (malcevMul c x y)
    _ = malcevMul c (malcevInv c (malcevMul c x y))
          (malcevMul c (malcevMul c x y) (malcevMul c (malcevInv c y) (malcevInv c x))) := by
        rw [hc.malcevMul_assoc_real, ← hc.malcevMul_assoc_real y,
          malcevMul_inv_right hc.strict hc.skew, malcevMul_zero_left hc.strict hc.skew,
          malcevMul_inv_right hc.strict hc.skew, malcevMul_zero_right hc.strict]
    _ = malcevMul c (malcevInv c y) (malcevInv c x) := by
        rw [← hc.malcevMul_assoc_real, malcevMul_inv_left hc.strict hc.skew,
          malcevMul_zero_left hc.strict hc.skew]

private lemma abstract_iter_conj {α : Type*} (mul : α → α → α) (inv : α → α) (e : α)
    (deriv : ℤ → (ℤ → α) → ℤ → α) (iterDeriv : List ℤ → (ℤ → α) → ℤ → α)
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hderiv : ∀ step u m, deriv step u m = mul (u (m + step)) (inv (u m)))
    (hmul_inv : ∀ x, mul x (inv x) = e) (hone_mul : ∀ x, mul e x = x)
    (hinv_mul : ∀ x y, inv (mul x y) = mul (inv y) (inv x))
    (hnil : ∀ u n, iterDeriv [] u n = u n)
    (hcons : ∀ step tl u n, iterDeriv (step :: tl) u n = iterDeriv tl (deriv step u) n)
    (A : α) :
    ∀ (hs : List ℤ), hs ≠ [] → ∀ (B : α) (u : ℤ → α) (n : ℤ),
      iterDeriv hs (fun m ↦ mul A (mul (u m) B)) n =
        mul (mul A (iterDeriv hs u n)) (inv A) := by
  have hsingle (step : ℤ) (B : α) (u : ℤ → α) (m : ℤ) :
      deriv step (fun k ↦ mul A (mul (u k) B)) m =
        mul A (mul (deriv step u m) (inv A)) := by
    rw [hderiv, hderiv, hinv_mul A (mul (u m) B), hinv_mul (u m) B]
    have hcancel : mul B (mul (inv B) (inv (u m))) = inv (u m) := by
      rw [← hassoc, hmul_inv, hone_mul]
    rw [hassoc A (mul (u (m + step)) B), ← hassoc (mul (u (m + step)) B),
      hassoc (u (m + step)) B, hcancel]
  intro hs
  induction hs with
  | nil => intro h; exact absurd rfl h
  | cons step tl ih =>
    intro _ B u n
    cases tl with
    | nil =>
      rw [hcons, hnil, hcons, hnil, hsingle step B u n, ← hassoc]
    | cons step2 tl2 =>
      rw [hcons step (step2 :: tl2), hcons step (step2 :: tl2)]
      have h1 : deriv step (fun m ↦ mul A (mul (u m) B)) =
          fun m ↦ mul A (mul (deriv step u m) (inv A)) :=
        funext fun m ↦ hsingle step B u m
      rw [h1]
      exact ih (List.cons_ne_nil step2 tl2) (inv A) (deriv step u) n

private lemma iterCoordDeriv_conj_mul_const {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (A : Fin d → ℝ) (hs : List ℤ) (hhs : hs ≠ []) (B : Fin d → ℝ)
    (u : ℤ → Fin d → ℝ) (n : ℤ) :
    iterCoordDeriv c hs (fun m ↦ malcevMul c A (malcevMul c (u m) B)) n =
      malcevMul c (malcevMul c A (iterCoordDeriv c hs u n)) (malcevInv c A) :=
  abstract_iter_conj (malcevMul c) (malcevInv c) 0 (coordDeriv c) (iterCoordDeriv c)
    hc.malcevMul_assoc_real (coordDeriv_apply c)
    (malcevMul_inv_right hc.strict hc.skew) (malcevMul_zero_left hc.strict hc.skew)
    (malcevInv_malcevMul_real hc) (fun u n ↦ congrFun (iterCoordDeriv_nil c u) n)
    (fun s t u n ↦ congrFun (iterCoordDeriv_cons c s t u) n) A hs hhs B u n

theorem isCoordPolySeq_gJoinSeq {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {g : ℤ → Fin d → ℝ}
    (hg : IsCoordPolySeq deg c g) (hg0 : g 0 = 0) (h : ℤ) :
    IsCoordPolySeq (degJoin deg h2) (cJoin deg h2 c) (gJoinSeq deg h2 c g h) := by
  have hcJ := hc.join h2
  rw [isCoordPolySeq_iff_iterCoordDeriv hcJ]
  have hprojL_iter : ∀ (hs : List ℤ) (n : ℤ),
      projL deg h2 c (iterCoordDeriv (cJoin deg h2 c) hs (gJoinSeq deg h2 c g h) n) =
        iterCoordDeriv c hs (vdcLeftSeq c g h) n := by
    intro hs
    induction hs with
    | nil => intro n; exact projL_gJoinSeq hc h2 hg hg0 h n
    | cons step tl ih =>
      intro n
      have hcomm : ∀ (f : ℤ → Fin (joinQuotDim deg + 1) → ℝ) (k : ℤ),
          projL deg h2 c (iterCoordDeriv (cJoin deg h2 c) (step :: tl) f k) =
            iterCoordDeriv c (step :: tl) (fun m ↦ projL deg h2 c (f m)) k := by
        clear ih n
        suffices ∀ (ls : List ℤ) (f : ℤ → Fin (joinQuotDim deg + 1) → ℝ) (k : ℤ),
            projL deg h2 c (iterCoordDeriv (cJoin deg h2 c) ls f k) =
              iterCoordDeriv c ls (fun m ↦ projL deg h2 c (f m)) k from this (step :: tl)
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons a ls ihs =>
          intro f k
          rw [iterCoordDeriv_cons, iterCoordDeriv_cons, ihs]
          congr 1; funext m
          rw [coordDeriv_apply, coordDeriv_apply, projL_malcevMul hc h2, projL_malcevInv hc h2]
      rw [hcomm]
      congr 1; funext m; exact projL_gJoinSeq hc h2 hg hg0 h m
  have hprojR_iter : ∀ (hs : List ℤ) (n : ℤ),
      projR deg h2 c (iterCoordDeriv (cJoin deg h2 c) hs (gJoinSeq deg h2 c g h) n) =
        iterCoordDeriv c hs g n := by
    intro hs
    suffices ∀ (ls : List ℤ) (f : ℤ → Fin (joinQuotDim deg + 1) → ℝ) (k : ℤ),
        projR deg h2 c (iterCoordDeriv (cJoin deg h2 c) ls f k) =
          iterCoordDeriv c ls (fun m ↦ projR deg h2 c (f m)) k by
      intro n
      rw [this hs]
      congr 1; funext m; exact projR_gJoinSeq hc h2 g h m
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons a ls ihs =>
      intro f k
      rw [iterCoordDeriv_cons, iterCoordDeriv_cons, ihs]
      congr 1; funext m
      rw [coordDeriv_apply, coordDeriv_apply, projR_malcevMul hc h2, projR_malcevInv hc h2]
  have hzero_g := (isCoordPolySeq_iff_iterCoordDeriv hc g).mp hg
  have hzero_exp (k : ℕ) (v : Fin d → ℝ) (hv : ∀ r : Fin d, deg r < k → v r = 0) :
      ∀ r : Fin d, deg r < k → malcevToExp c v r = 0 := by
    intro r hr
    have h1 := hasWeightedDeg_malcevToExp hc.graded (d₀ := k)
      (U := fun i ↦ Polynomial.C (v i)) (fun i ↦ ⟨fun hi ↦ by simp [hv i hi], by simp⟩) r
    have hev := congrArg (Polynomial.aeval (0 : ℝ)) (h1.1 hr)
    have hmap := map_malcevToExp (Polynomial.aeval (0 : ℝ)) hc.strict
      (fun i ↦ Polynomial.C (v i)) r
    simpa only [Function.comp_def, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, map_zero] using hmap.symm.trans hev
  intro hs n a ha
  set w := iterCoordDeriv (cJoin deg h2 c) hs (gJoinSeq deg h2 c g h) n
  have hexp_zero : ∀ b : Fin (joinQuotDim deg + 1), degJoin deg h2 b < hs.length →
      malcevToExp (cJoin deg h2 c) w b = 0 := by
    intro b hb
    have h1 := (joinEquiv deg h2).symm_apply_apply b
    rw [← h1]
    cases hq : joinEquiv deg h2 b with
    | inl r =>
      have hdr : deg r < hs.length := by simpa only [degJoin_apply, hq, joinRawDeg_inl] using hb
      have hlinR : linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w) =
          malcevToExp c (iterCoordDeriv c hs g n) := by
        rw [← hprojR_iter hs n, projR_def, malcevToExp_expToMalcev hc.strict]
      have hRb := congrFun hlinR r
      rw [linJoinR_apply] at hRb
      rw [hRb]
      exact hzero_exp hs.length _ (fun i hi ↦ hzero_g hs n i hi) r hdr
    | inr r =>
      have hdr : deg r.val ≤ hs.length := by
        have := r.property; simp only [degJoin_apply, hq, joinRawDeg_inr] at hb; omega
      have hhs_ne : hs ≠ [] := by
        intro hnil; subst hnil; have := r.property; simp at hdr; omega
      have hlinL : linJoinL deg h2 (malcevToExp (cJoin deg h2 c) w) =
          malcevToExp c (iterCoordDeriv c hs (vdcLeftSeq c g h) n) := by
        rw [← hprojL_iter hs n, projL_def, malcevToExp_expToMalcev hc.strict]
      have hlinR : linJoinR deg h2 (malcevToExp (cJoin deg h2 c) w) =
          malcevToExp c (iterCoordDeriv c hs g n) := by
        rw [← hprojR_iter hs n, projR_def, malcevToExp_expToMalcev hc.strict]
      have hLr := congrFun hlinL r.val
      have hRr := congrFun hlinR r.val
      simp only [linJoinL_apply, linJoinR_apply, r.property, ↓reduceDIte] at hLr hRr
      have hshift_iter : ∀ (ls : List ℤ) (f : ℤ → Fin d → ℝ) (m : ℤ),
          iterCoordDeriv c ls (fun k ↦ f (k + h)) m = iterCoordDeriv c ls f (m + h) := by
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons step tl ih =>
          intro f m
          rw [iterCoordDeriv_cons, iterCoordDeriv_cons]
          have hcd : coordDeriv c step (fun k ↦ f (k + h)) =
              fun k ↦ coordDeriv c step f (k + h) := by
            funext k; simp [coordDeriv_apply, add_right_comm]
          rw [hcd, ih]
      have hvdc_eq : iterCoordDeriv c hs (vdcLeftSeq c g h) n =
          malcevMul c (malcevMul c (malcevInv c (malcevModInt c (g h)))
            (iterCoordDeriv c hs g (n + h)))
            (malcevInv c (malcevInv c (malcevModInt c (g h)))) := by
        rw [← hshift_iter hs g n]
        exact iterCoordDeriv_conj_mul_const hc _ hs hhs_ne _ (fun m ↦ g (m + h)) n
      have hexp_conj : malcevToExp c (iterCoordDeriv c hs (vdcLeftSeq c g h) n) r.val =
          malcevToExp c (iterCoordDeriv c hs g (n + h)) r.val := by
        have hneg_inv : malcevToExp c (malcevInv c (malcevInv c (malcevModInt c (g h)))) =
            -malcevToExp c (malcevInv c (malcevModInt c (g h))) := by
          rw [malcevInv_def, malcevToExp_expToMalcev hc.strict]
        rw [hvdc_eq, malcevMul_def, malcevMul_def, malcevToExp_expToMalcev hc.strict,
          malcevToExp_expToMalcev hc.strict, hneg_inv]
        exact bchCoord_conj_eq_of_lt hc
          (hzero_exp hs.length _ (fun i hi ↦ hzero_g hs (n + h) i hi)) hdr
      have hexp_shift : malcevToExp c (iterCoordDeriv c hs g (n + h)) r.val =
          malcevToExp c (iterCoordDeriv c hs g n) r.val := by
        have hlen_pos : 1 ≤ hs.length := List.length_pos_iff.mpr hhs_ne
        have hdiff_zero : bchCoord c (malcevToExp c (iterCoordDeriv c hs g (n + h)))
            (-malcevToExp c (iterCoordDeriv c hs g n)) r.val = 0 := by
          have hstep_h : ∀ (ls : List ℤ) (f : ℤ → Fin d → ℝ) (m : ℤ),
              iterCoordDeriv c (ls ++ [h]) f m =
                malcevMul c (iterCoordDeriv c ls f (m + h))
                  (malcevInv c (iterCoordDeriv c ls f m)) := by
            intro ls
            induction ls with
            | nil => intro f m; simp [iterCoordDeriv_cons, iterCoordDeriv_nil, coordDeriv_apply]
            | cons step tl ih =>
              intro f m
              simp only [List.cons_append, iterCoordDeriv_cons]
              exact ih (coordDeriv c step f) m
          have hz_all : ∀ i : Fin d, deg i < hs.length + 1 →
              iterCoordDeriv c (hs ++ [h]) g n i = 0 := fun i hi ↦
            hzero_g (hs ++ [h]) n i (by rw [List.length_append, List.length_singleton]; exact hi)
          have hz_exp := hzero_exp (hs.length + 1) _ hz_all r.val (by omega)
          rw [hstep_h hs g n, malcevMul_def, malcevInv_def, malcevToExp_expToMalcev hc.strict,
            malcevToExp_expToMalcev hc.strict] at hz_exp
          exact hz_exp
        have hadd := bchCoord_eq_add_of_lt_add hc (i := hs.length) (j := hs.length)
          (x := malcevToExp c (iterCoordDeriv c hs g (n + h)))
          (y := -malcevToExp c (iterCoordDeriv c hs g n))
          (hzero_exp hs.length _ (fun i hi ↦ hzero_g hs (n + h) i hi))
          (fun i hi ↦ by
            rw [Pi.neg_apply, neg_eq_zero]
            exact hzero_exp hs.length _ (fun j hj ↦ hzero_g hs n j hj) i hi)
          (r := r.val) (by omega)
        rw [hadd, Pi.neg_apply] at hdiff_zero
        linarith
      linarith
  have h1 := hasWeightedDeg_expToMalcev hcJ.graded (d₀ := hs.length)
    (U := fun i ↦ Polynomial.C (malcevToExp (cJoin deg h2 c) w i))
    (fun i ↦ ⟨fun hi ↦ by simp [hexp_zero i hi], by simp⟩) a
  have hev := congrArg (Polynomial.aeval (0 : ℝ)) (h1.1 ha)
  have hmap := map_expToMalcev (Polynomial.aeval (0 : ℝ)) hcJ.strict
    (fun i ↦ Polynomial.C (malcevToExp (cJoin deg h2 c) w i)) a
  have hback : expToMalcev (cJoin deg h2 c) (malcevToExp (cJoin deg h2 c) w) a = w a :=
    congrFun (expToMalcev_malcevToExp hcJ.strict w) a
  rw [← hback]
  simpa only [Function.comp_def, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, map_zero] using hmap.symm.trans hev

/-! ### Section 5: Van der Corput Observable $F_h^\square$ on $G^\square$ -/

/-- Van der Corput observable on $G^\square$ associated with shift $h$ and observable $F$:
$F_h^\square(w) = F(\{g(h)\} \cdot \Phi_L(w)) \cdot \overline{F(\Phi_R(w))}$. -/
noncomputable def FJoin {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (g : ℤ → Fin d → ℝ) (h : ℤ)
    (F : (Fin d → ℝ) → ℂ) (w : Fin (joinQuotDim deg + 1) → ℝ) : ℂ :=
  F (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w)) *
    star (F (projR deg h2 c w))

@[simp] theorem FJoin_apply {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (g : ℤ → Fin d → ℝ) (h : ℤ)
    (F : (Fin d → ℝ) → ℂ) (w : Fin (joinQuotDim deg + 1) → ℝ) :
    FJoin deg h2 c g h F w =
      F (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w)) *
        star (F (projR deg h2 c w)) :=
  rfl

theorem FJoin_gJoinSeq {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {g : ℤ → Fin d → ℝ}
    (hg : IsCoordPolySeq deg c g) (hg0 : g 0 = 0)
    {F : (Fin d → ℝ) → ℂ} (hF_per : IsRightIntPeriodic c F) (h n : ℤ) :
    FJoin deg h2 c g h F (gJoinSeq deg h2 c g h n) =
      F (g (n + h)) * star (F (g n)) := by
  rw [FJoin_apply, projL_gJoinSeq hc h2 hg hg0 h n, projR_gJoinSeq hc h2 g h n, vdcLeftSeq,
    ← hc.malcevMul_assoc_real, malcevMul_inv_right hc.strict hc.skew,
    malcevMul_zero_left hc.strict hc.skew, hF_per]

theorem norm_FJoin_le {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (c : Fin d → Fin d → Fin d → ℝ) (g : ℤ → Fin d → ℝ) (h : ℤ)
    {F : (Fin d → ℝ) → ℂ} {B : ℝ} (hB : 0 ≤ B) (hF_bdd : ∀ x, ‖F x‖ ≤ B)
    (w : Fin (joinQuotDim deg + 1) → ℝ) :
    ‖FJoin deg h2 c g h F w‖ ≤ B ^ 2 := by
  rw [FJoin_apply, norm_mul, norm_star, sq]
  exact mul_le_mul (hF_bdd _) (hF_bdd _) (norm_nonneg _) hB

theorem FJoin_rightIntPeriodic {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hlat : IsCoordLattice c) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (g : ℤ → Fin d → ℝ) (h : ℤ)
    {F : (Fin d → ℝ) → ℂ} (hF_per : IsRightIntPeriodic c F) :
    IsRightIntPeriodic (cJoin deg h2 c) (FJoin deg h2 c g h F) := by
  intro w γ
  obtain ⟨zL, hzL⟩ := exists_int_projL hc hlat h2 γ
  obtain ⟨zR, hzR⟩ := exists_int_projR hc hlat h2 γ
  rw [FJoin_apply, FJoin_apply, projL_malcevMul hc h2, projR_malcevMul hc h2,
    hzL, hzR, ← hc.malcevMul_assoc_real, hF_per, hF_per]

theorem FJoin_last_inv {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ r : Fin d, r ≤ r_last)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (g : ℤ → Fin d → ℝ) (h : ℤ)
    {F : (Fin d → ℝ) → ℂ} {k : ℤ}
    (hfreq : ∀ (x : Fin d → ℝ) (t : ℝ),
      F (Function.update x r_last (x r_last + t)) =
        charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) * F x)
    (w : Fin (joinQuotDim deg + 1) → ℝ) (t : ℝ) :
    FJoin deg h2 c g h F
      (Function.update w (Fin.last (joinQuotDim deg))
        (w (Fin.last (joinQuotDim deg)) + t)) =
      FJoin deg h2 c g h F w := by
  have hcJ := hc.join h2
  have hlast_eq := joinEquiv_last_eq hc.2.2.2.2.2.1 hlast h2
  have hupd : Function.update w (Fin.last (joinQuotDim deg))
      (w (Fin.last (joinQuotDim deg)) + t) =
      malcevMul (cJoin deg h2 c) (Pi.single (Fin.last (joinQuotDim deg)) t) w :=
    (malcevMul_single_last_left hcJ.strict hcJ.skew hcJ.bchCoord_assoc_real Fin.le_last t w).symm
  rw [FJoin_apply, FJoin_apply, hupd, projL_malcevMul hc h2, projR_malcevMul hc h2,
    projL_single hc h2, projR_single hc h2, hlast_eq, joinRawOrig_inl]
  have hL : malcevMul c (malcevModInt c (g h))
      (malcevMul c (Pi.single r_last t) (projL deg h2 c w)) =
      Function.update (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w)) r_last
        (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w) r_last + t) := by
    rw [malcevMul_single_last_left hc.strict hc.skew hc.bchCoord_assoc_real hlast,
      ← malcevMul_single_last_right hc.strict hc.skew hlast, ← hc.malcevMul_assoc_real,
      malcevMul_single_last_right hc.strict hc.skew hlast]
  have hR : malcevMul c (Pi.single r_last t) (projR deg h2 c w) =
      Function.update (projR deg h2 c w) r_last (projR deg h2 c w r_last + t) :=
    malcevMul_single_last_left hc.strict hc.skew hc.bchCoord_assoc_real hlast t _
  rw [hL, hR, hfreq, hfreq, star_mul']
  have hunit : charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) *
      star (charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ)))) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_charExp]; simp
  calc charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) *
        F (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w)) *
        (star (charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ)))) *
          star (F (projR deg h2 c w)))
    _ = (charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) *
          star (charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))))) *
          (F (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w)) *
            star (F (projR deg h2 c w))) := by ring
    _ = F (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w)) *
          star (F (projR deg h2 c w)) := by rw [hunit, one_mul]

theorem continuous_FJoin {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (_hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) (g : ℤ → Fin d → ℝ) (h : ℤ)
    {F : (Fin d → ℝ) → ℂ} (hF_cont : Continuous F) :
    Continuous (FJoin deg h2 c g h F) := by
  have hlinL_cont : Continuous (linJoinL deg h2 (A := ℝ)) :=
    continuous_pi fun r ↦ continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_apply a)
  have hlinR_cont : Continuous (linJoinR deg h2 (A := ℝ)) :=
    continuous_pi fun r ↦ continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_apply a)
  have hprojL_cont : Continuous (projL deg h2 c) :=
    (continuous_expToMalcev c).comp (hlinL_cont.comp (continuous_malcevToExp (cJoin deg h2 c)))
  have hprojR_cont : Continuous (projR deg h2 c) :=
    (continuous_expToMalcev c).comp (hlinR_cont.comp (continuous_malcevToExp (cJoin deg h2 c)))
  exact (hF_cont.comp ((continuous_malcevMul c).comp (continuous_const.prodMk hprojL_cont))).mul
    (continuous_star.comp (hF_cont.comp hprojR_cont))

theorem integral_FJoin_eq_zero {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hlat : IsCoordLattice c) {r_last : Fin d} (hlast : ∀ r : Fin d, r ≤ r_last)
    (h2_last : 2 ≤ deg r_last) (g : ℤ → Fin d → ℝ) (h : ℤ)
    {F : (Fin d → ℝ) → ℂ} (hF_cont : Continuous F) (hF_per : IsRightIntPeriodic c F)
    {k : ℤ} (hk : k ≠ 0)
    (hfreq : ∀ (x : Fin d → ℝ) (t : ℝ),
      F (Function.update x r_last (x r_last + t)) =
        charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) * F x) :
    ∫ w, FJoin deg ⟨r_last, h2_last⟩ c g h F w ∂unitCubeMeasure (joinQuotDim deg + 1) = 0 := by
  let h2 : ∃ r : Fin d, 2 ≤ deg r := ⟨r_last, h2_last⟩
  have hcJ := hc.join h2
  let aY : Fin (joinQuotDim deg + 1) := (joinEquiv deg h2).symm (Sum.inr ⟨r_last, h2_last⟩)
  let t : ℝ := 1 / (2 * (k : ℝ))
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hch : charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) = -1 := by
    have hkt : (k : ℝ) * t = 1 / 2 := by dsimp only [t]; field_simp [hkR]
    rw [hkt, charExp_mk]
    have hexp : (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
  have hshift := integral_unitCubeMeasure_malcevMul_left hcJ.strict
    (FJoin_rightIntPeriodic hc hlat h2 g h hF_per)
    (continuous_FJoin hc h2 g h hF_cont).aestronglyMeasurable (Pi.single aY t)
  have hI : ∫ w, FJoin deg h2 c g h F w ∂unitCubeMeasure (joinQuotDim deg + 1) =
      -(∫ w, FJoin deg h2 c g h F w ∂unitCubeMeasure (joinQuotDim deg + 1)) := by
    calc ∫ w, FJoin deg h2 c g h F w ∂unitCubeMeasure (joinQuotDim deg + 1)
      _ = ∫ w, FJoin deg h2 c g h F (malcevMul (cJoin deg h2 c) (Pi.single aY t) w)
            ∂unitCubeMeasure (joinQuotDim deg + 1) := hshift.symm
      _ = ∫ w, (-1 : ℂ) * FJoin deg h2 c g h F w ∂unitCubeMeasure (joinQuotDim deg + 1) := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only
          rw [FJoin_apply, FJoin_apply, projL_malcevMul hc h2, projR_malcevMul hc h2,
            projL_single hc h2, projR_single hc h2]
          simp only [aY, Equiv.apply_symm_apply, joinRawOrig_inr,
            malcevMul_zero_left hc.strict hc.skew]
          have hL : malcevMul c (malcevModInt c (g h))
              (malcevMul c (Pi.single r_last t) (projL deg h2 c w)) =
              Function.update (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w)) r_last
                (malcevMul c (malcevModInt c (g h)) (projL deg h2 c w) r_last + t) := by
            rw [malcevMul_single_last_left hc.strict hc.skew hc.bchCoord_assoc_real hlast,
              ← malcevMul_single_last_right hc.strict hc.skew hlast, ← hc.malcevMul_assoc_real,
              malcevMul_single_last_right hc.strict hc.skew hlast]
          rw [hL, hfreq, hch, mul_assoc]
      _ = -(∫ w, FJoin deg h2 c g h F w ∂unitCubeMeasure (joinQuotDim deg + 1)) := by
          rw [integral_const_mul]; ring
  have h2z : (2 : ℂ) * ∫ w, FJoin deg h2 c g h F w ∂unitCubeMeasure (joinQuotDim deg + 1) = 0 := by
    linear_combination hI
  exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero

theorem exists_FJoin_leftMalcevLip (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ,
      ∀ (s : ℕ) (Q : ℝ) (deg : Fin d → ℕ) (c : Fin d → Fin d → Fin d → ℝ),
        IsCoordMalcev s d Q deg c →
        ∀ (h2 : ∃ r : Fin d, 2 ≤ deg r)
        (g : ℤ → Fin d → ℝ) (h : ℤ) (F : (Fin d → ℝ) → ℂ) (B L : ℝ),
        0 ≤ B → 0 ≤ L → (∀ x, ‖F x‖ ≤ B) → IsLeftMalcevLip c L F →
        IsLeftMalcevLip (cJoin deg h2 c) (C * Q ^ E * (B ^ 2 + B * L))
          (FJoin deg h2 c g h F) := by
  have hlip_m : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ,
      ∀ (s : ℕ) (Q : ℝ) (deg : Fin d → ℕ) (c : Fin d → Fin d → Fin d → ℝ),
        IsCoordMalcev s d Q deg c →
        ∀ (h2 : ∃ r : Fin d, 2 ≤ deg r),
        joinQuotDim deg + 1 = m →
        ∀ (g : ℤ → Fin d → ℝ) (h : ℤ) (F : (Fin d → ℝ) → ℂ) (B L : ℝ),
        0 ≤ B → 0 ≤ L → (∀ x, ‖F x‖ ≤ B) → IsLeftMalcevLip c L F →
        IsLeftMalcevLip (cJoin deg h2 c) (C * Q ^ E * (B ^ 2 + B * L))
          (FJoin deg h2 c g h F) := by
    intro m
    obtain ⟨C_me, hC_me, E_me, h_me⟩ := exists_malcevToExp_lip m
    obtain ⟨C_em, hC_em, E_em, h_em⟩ := exists_expToMalcev_lip d
    obtain ⟨C_inv, hC_inv, E_inv, h_inv⟩ := exists_malcevInv_bound d
    obtain ⟨C_mulB, hC_mulB, E_mulB, h_mulB⟩ := exists_malcevMul_bound d
    obtain ⟨C_mulL, hC_mulL, E_mulL, h_mulL⟩ := exists_malcevMul_lip d
    set M₁ : ℝ := 2 * C_me
    set E₁ : ℕ := E_me
    set C_proj : ℝ := C_em * (2 * C_me) ^ E_em * (2 * C_me)
    set E_proj : ℕ := E_em + E_em * E_me + E_me
    set M_p : ℝ := max 1 (max C_proj C_inv)
    set E_p : ℕ := max E_proj E_inv
    set C_m1 : ℝ := C_mulL * M_p ^ E_mulL * C_proj
    set E_m1 : ℕ := E_mulL + E_mulL * E_p + E_proj
    set M_b : ℝ := max 1 (max (C_mulB * M_p ^ E_mulB) C_inv)
    set E_b : ℕ := max (E_mulB + E_mulB * E_p) E_inv
    set C_conj : ℝ := C_mulL * M_b ^ E_mulL * C_m1
    set E_conj : ℕ := E_mulL + E_mulL * E_b + E_m1
    set C : ℝ := max 2 ((d : ℝ) * (C_conj + C_proj))
    set E : ℕ := max E_conj E_proj
    refine ⟨C, by dsimp only [C]; linarith [le_max_left (2 : ℝ) ((d : ℝ) * (C_conj + C_proj))],
      E, fun s Q deg c hc h2 hm g h F B L hB hL hF_bdd hF_lip ε w ↦ ?_⟩
    have hQ1 : 1 ≤ Q := by linarith [hc.2.2.1]
    have hC_ge2 : 2 ≤ C := le_max_left _ _
    have hQE1 : 1 ≤ Q ^ E := one_le_pow₀ hQ1
    by_cases hsum1 : 1 < ∑ a : Fin (joinQuotDim deg + 1), |ε a|
    · calc ‖FJoin deg h2 c g h F (malcevMul (cJoin deg h2 c) ε w) - FJoin deg h2 c g h F w‖
        _ ≤ ‖FJoin deg h2 c g h F (malcevMul (cJoin deg h2 c) ε w)‖ +
              ‖FJoin deg h2 c g h F w‖ := norm_sub_le _ _
        _ ≤ B ^ 2 + B ^ 2 :=
            add_le_add (norm_FJoin_le _ _ _ _ _ hB hF_bdd _) (norm_FJoin_le _ _ _ _ _ hB hF_bdd _)
        _ = 2 * B ^ 2 := by ring
        _ ≤ C * Q ^ E * (B ^ 2 + B * L) * ∑ a : Fin (joinQuotDim deg + 1), |ε a| := by
            have h1 : 2 ≤ C * Q ^ E := by nlinarith
            have h2' : B ^ 2 ≤ B ^ 2 + B * L := by nlinarith [mul_nonneg hB hL]
            have h3 : 2 * B ^ 2 ≤ C * Q ^ E * (B ^ 2 + B * L) :=
              mul_le_mul h1 h2' (sq_nonneg B) (by positivity)
            nlinarith [sq_nonneg B]
    · push Not at hsum1
      set δ : ℝ := ∑ a : Fin (joinQuotDim deg + 1), |ε a|
      have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hε_le_δ (a : Fin (joinQuotDim deg + 1)) : |ε a| ≤ δ :=
        Finset.single_le_sum (f := fun b ↦ |ε b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
      have hε_le1 (a : Fin (joinQuotDim deg + 1)) : |ε a| ≤ 1 := (hε_le_δ a).trans hsum1
      have hc_bd : ∀ i j r : Fin d, |c i j r| ≤ Q := hc.abs_c_le
      have hcJ_bd : ∀ a b k : Fin (joinQuotDim deg + 1), |cJoin deg h2 c a b k| ≤ Q := by
        intro a b k
        simp only [cJoin_apply]
        cases joinEquiv deg h2 a <;> cases joinEquiv deg h2 b <;> cases joinEquiv deg h2 k <;>
          simp only [joinRawStruct_def]
        all_goals first | exact hc_bd _ _ _ | (simp; linarith)
      have hme_bd (a : Fin (joinQuotDim deg + 1)) :
          |malcevToExp (cJoin deg h2 c) ε a| ≤ C_me * Q ^ E_me * δ := by
        subst hm
        have hlip := h_me (cJoin deg h2 c) Q 1 δ ε 0 hQ1 le_rfl hδ0 hcJ_bd hε_le1
          (fun _ ↦ by simp) (fun b ↦ by simpa using hε_le_δ b) a
        rw [malcevToExp_zero (cJoin_strict hc h2), Pi.zero_apply, sub_zero, mul_one] at hlip
        exact hlip
      have hlinL_bd (r : Fin d) :
          |linJoinL deg h2 (malcevToExp (cJoin deg h2 c) ε) r| ≤ 2 * C_me * Q ^ E_me * δ := by
        rw [linJoinL_apply]
        split_ifs
        · calc |malcevToExp (cJoin deg h2 c) ε _ + malcevToExp (cJoin deg h2 c) ε _|
            _ ≤ |malcevToExp (cJoin deg h2 c) ε _| + |malcevToExp (cJoin deg h2 c) ε _| :=
                abs_add_le _ _
            _ ≤ C_me * Q ^ E_me * δ + C_me * Q ^ E_me * δ := add_le_add (hme_bd _) (hme_bd _)
            _ = 2 * C_me * Q ^ E_me * δ := by ring
        · rw [add_zero]
          have h1 := hme_bd ((joinEquiv deg h2).symm (Sum.inl r))
          have hnn : 0 ≤ C_me * Q ^ E_me * δ := by positivity
          linarith
      have hlinR_bd (r : Fin d) :
          |linJoinR deg h2 (malcevToExp (cJoin deg h2 c) ε) r| ≤ 2 * C_me * Q ^ E_me * δ := by
        rw [linJoinR_apply]
        have h1 := hme_bd ((joinEquiv deg h2).symm (Sum.inl r))
        have hnn : 0 ≤ C_me * Q ^ E_me * δ := by positivity
        linarith
      have hM1_ge1 : 1 ≤ M₁ * Q ^ E₁ := by
        have : 1 ≤ Q ^ E₁ := one_le_pow₀ hQ1
        dsimp only [M₁]; nlinarith
      have hprojL_bd (r : Fin d) : |projL deg h2 c ε r| ≤ C_proj * Q ^ E_proj * δ := by
        have hlip := h_em c Q (M₁ * Q ^ E₁) (2 * C_me * Q ^ E_me * δ)
          (linJoinL deg h2 (malcevToExp (cJoin deg h2 c) ε)) 0 hQ1 hM1_ge1 (by positivity) hc_bd
          (fun i ↦ (hlinL_bd i).trans (by
            dsimp only [M₁, E₁]
            have : 0 ≤ 2 * C_me * Q ^ E_me := by positivity
            nlinarith))
          (fun _ ↦ by simp; linarith)
          (fun i ↦ by simpa using hlinL_bd i) r
        rw [expToMalcev_zero hc.strict, Pi.zero_apply, sub_zero] at hlip
        refine hlip.trans_eq ?_
        dsimp only [C_proj, E_proj, M₁, E₁]
        rw [show Q * (2 * C_me * Q ^ E_me) = (2 * C_me) * (Q * Q ^ E_me) by ring,
          mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]
        ring
      have hprojR_bd (r : Fin d) : |projR deg h2 c ε r| ≤ C_proj * Q ^ E_proj * δ := by
        have hlip := h_em c Q (M₁ * Q ^ E₁) (2 * C_me * Q ^ E_me * δ)
          (linJoinR deg h2 (malcevToExp (cJoin deg h2 c) ε)) 0 hQ1 hM1_ge1 (by positivity) hc_bd
          (fun i ↦ (hlinR_bd i).trans (by
            dsimp only [M₁, E₁]
            have : 0 ≤ 2 * C_me * Q ^ E_me := by positivity
            nlinarith))
          (fun _ ↦ by simp; linarith)
          (fun i ↦ by simpa using hlinR_bd i) r
        rw [expToMalcev_zero hc.strict, Pi.zero_apply, sub_zero] at hlip
        refine hlip.trans_eq ?_
        dsimp only [C_proj, E_proj, M₁, E₁]
        rw [show Q * (2 * C_me * Q ^ E_me) = (2 * C_me) * (Q * Q ^ E_me) by ring,
          mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]
        ring
      let a0 : Fin d → ℝ := malcevModInt c (g h)
      have ha0_bd (r : Fin d) : |a0 r| ≤ 1 := by
        have hm0 := malcevModInt_mem_Ico hc.strict (g h) r
        rw [abs_of_nonneg hm0.1]; linarith [hm0.2]
      have hMp_ge1 : 1 ≤ M_p * Q ^ E_p :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hQ1)
      have ha0_Mp (r : Fin d) : |a0 r| ≤ M_p * Q ^ E_p := (ha0_bd r).trans hMp_ge1
      have hprojL_Mp (r : Fin d) : |projL deg h2 c ε r| ≤ M_p * Q ^ E_p := by
        calc |projL deg h2 c ε r| ≤ C_proj * Q ^ E_proj * δ := hprojL_bd r
          _ ≤ C_proj * Q ^ E_proj * 1 :=
              mul_le_mul_of_nonneg_left hsum1 (by positivity)
          _ = C_proj * Q ^ E_proj := mul_one _
          _ ≤ M_p * Q ^ E_p :=
              mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
                (pow_le_pow_right₀ hQ1 (le_max_left _ _)) (by positivity)
                (le_trans zero_le_one (le_max_left _ _))
      have hm1_lip (r : Fin d) :
          |malcevMul c a0 (projL deg h2 c ε) r - a0 r| ≤ C_m1 * Q ^ E_m1 * δ := by
        have hlip := h_mulL c Q (M_p * Q ^ E_p) (C_proj * Q ^ E_proj * δ)
          a0 (projL deg h2 c ε) a0 0 hQ1 hMp_ge1 (by positivity) hc_bd
          ha0_Mp hprojL_Mp ha0_Mp (fun _ ↦ by simp; linarith)
          (fun _ ↦ by simp only [sub_self, abs_zero]; positivity)
          (fun i ↦ by simpa using hprojL_bd i) r
        rw [malcevMul_zero_right hc.strict] at hlip
        refine hlip.trans_eq ?_
        dsimp only [C_m1, E_m1]
        rw [show Q * (M_p * Q ^ E_p) = M_p * (Q * Q ^ E_p) by ring,
          mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]
        ring
      have hMb_ge1 : 1 ≤ M_b * Q ^ E_b :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hQ1)
      have ha0_Mb (r : Fin d) : |a0 r| ≤ M_b * Q ^ E_b := (ha0_bd r).trans hMb_ge1
      have hinv_Mb (r : Fin d) : |malcevInv c a0 r| ≤ M_b * Q ^ E_b := by
        have h1 := h_inv c Q 1 a0 hQ1 le_rfl hc_bd ha0_bd r
        rw [mul_one] at h1
        exact h1.trans (mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
          (pow_le_pow_right₀ hQ1 (le_max_right _ _)) (by positivity)
          (le_trans zero_le_one (le_max_left _ _)))
      have hm1_Mb (r : Fin d) : |malcevMul c a0 (projL deg h2 c ε) r| ≤ M_b * Q ^ E_b := by
        have h1 := h_mulB c Q (M_p * Q ^ E_p) a0 (projL deg h2 c ε) hQ1 hMp_ge1 hc_bd
          ha0_Mp hprojL_Mp r
        have h2' : C_mulB * (Q * (M_p * Q ^ E_p)) ^ E_mulB =
            (C_mulB * M_p ^ E_mulB) * Q ^ (E_mulB + E_mulB * E_p) := by
          rw [show Q * (M_p * Q ^ E_p) = M_p * (Q * Q ^ E_p) by ring,
            mul_pow, mul_pow, ← pow_mul, pow_add]; ring
        rw [h2'] at h1
        exact h1.trans (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
          (pow_le_pow_right₀ hQ1 (le_max_left _ _)) (by positivity)
          (le_trans zero_le_one (le_max_left _ _)))
      let δL : Fin d → ℝ :=
        malcevMul c (malcevMul c a0 (projL deg h2 c ε)) (malcevInv c a0)
      have hδL_bd (r : Fin d) : |δL r| ≤ C_conj * Q ^ E_conj * δ := by
        have hlip := h_mulL c Q (M_b * Q ^ E_b) (C_m1 * Q ^ E_m1 * δ)
          (malcevMul c a0 (projL deg h2 c ε)) (malcevInv c a0) a0 (malcevInv c a0)
          hQ1 hMb_ge1 (by positivity) hc_bd hm1_Mb hinv_Mb ha0_Mb hinv_Mb
          hm1_lip (fun _ ↦ by simp only [sub_self, abs_zero]; positivity) r
        rw [malcevMul_inv_right hc.strict hc.skew, Pi.zero_apply, sub_zero] at hlip
        refine hlip.trans_eq ?_
        dsimp only [C_conj, E_conj]
        rw [show Q * (M_b * Q ^ E_b) = M_b * (Q * Q ^ E_b) by ring,
          mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]
        ring
      have hL_eq : malcevMul c a0 (projL deg h2 c (malcevMul (cJoin deg h2 c) ε w)) =
          malcevMul c δL (malcevMul c a0 (projL deg h2 c w)) := by
        dsimp only [δL]
        rw [projL_malcevMul hc h2]
        simp only [hc.malcevMul_assoc_real]
        congr 1; congr 1
        rw [← hc.malcevMul_assoc_real (malcevInv c a0), malcevMul_inv_left hc.strict hc.skew,
          malcevMul_zero_left hc.strict hc.skew]
      have hsplit : FJoin deg h2 c g h F (malcevMul (cJoin deg h2 c) ε w) - FJoin deg h2 c g h F w =
          (F (malcevMul c δL (malcevMul c a0 (projL deg h2 c w))) -
            F (malcevMul c a0 (projL deg h2 c w))) *
              star (F (projR deg h2 c (malcevMul (cJoin deg h2 c) ε w))) +
          F (malcevMul c a0 (projL deg h2 c w)) *
            star (F (malcevMul c (projR deg h2 c ε) (projR deg h2 c w)) -
              F (projR deg h2 c w)) := by
        rw [FJoin_apply, FJoin_apply, ← hL_eq, ← projR_malcevMul hc h2 ε w, star_sub]
        ring
      have hsum_L : ∑ r : Fin d, |δL r| ≤ (d : ℝ) * C_conj * Q ^ E_conj * δ := by
        calc ∑ r : Fin d, |δL r|
          _ ≤ ∑ _ : Fin d, C_conj * Q ^ E_conj * δ := Finset.sum_le_sum fun r _ ↦ hδL_bd r
          _ = (d : ℝ) * C_conj * Q ^ E_conj * δ := by simp [mul_assoc]
      have hsum_R : ∑ r : Fin d, |projR deg h2 c ε r| ≤ (d : ℝ) * C_proj * Q ^ E_proj * δ := by
        calc ∑ r : Fin d, |projR deg h2 c ε r|
          _ ≤ ∑ _ : Fin d, C_proj * Q ^ E_proj * δ := Finset.sum_le_sum fun r _ ↦ hprojR_bd r
          _ = (d : ℝ) * C_proj * Q ^ E_proj * δ := by simp [mul_assoc]
      have hC_ge : (d : ℝ) * (C_conj + C_proj) ≤ C := le_max_right _ _
      calc ‖FJoin deg h2 c g h F (malcevMul (cJoin deg h2 c) ε w) - FJoin deg h2 c g h F w‖
        _ ≤ ‖F (malcevMul c δL (malcevMul c a0 (projL deg h2 c w))) -
              F (malcevMul c a0 (projL deg h2 c w))‖ *
              ‖star (F (projR deg h2 c (malcevMul (cJoin deg h2 c) ε w)))‖ +
            ‖F (malcevMul c a0 (projL deg h2 c w))‖ *
              ‖star (F (malcevMul c (projR deg h2 c ε) (projR deg h2 c w)) -
                F (projR deg h2 c w))‖ := by
            rw [hsplit]
            exact (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_mul _ _))
              (le_of_eq (norm_mul _ _)))
        _ ≤ (L * ∑ r : Fin d, |δL r|) * B +
              B * (L * ∑ r : Fin d, |projR deg h2 c ε r|) := by
            rw [norm_star, norm_star]
            exact add_le_add
              (mul_le_mul (hF_lip _ _) (hF_bdd _) (norm_nonneg _)
                (mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
              (mul_le_mul (hF_bdd _) (hF_lip _ _) (norm_nonneg _) hB)
        _ ≤ (L * ((d : ℝ) * C_conj * Q ^ E_conj * δ)) * B +
              B * (L * ((d : ℝ) * C_proj * Q ^ E_proj * δ)) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_L hL) hB)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_R hL) hB)
        _ ≤ (L * ((d : ℝ) * C_conj * Q ^ E * δ)) * B +
              B * (L * ((d : ℝ) * C_proj * Q ^ E * δ)) := by
            have hE1 : Q ^ E_conj ≤ Q ^ E := pow_le_pow_right₀ hQ1 (le_max_left _ _)
            have hE2 : Q ^ E_proj ≤ Q ^ E := pow_le_pow_right₀ hQ1 (le_max_right _ _)
            have hC1 : 0 ≤ C_conj := by positivity
            have hC2 : 0 ≤ C_proj := by positivity
            gcongr
        _ = (d : ℝ) * (C_conj + C_proj) * Q ^ E * (B * L) * δ := by ring
        _ ≤ C * Q ^ E * (B ^ 2 + B * L) * δ := by
            have hBL : B * L ≤ B ^ 2 + B * L := by nlinarith [sq_nonneg B]
            have hnn1 : 0 ≤ (d : ℝ) * (C_conj + C_proj) * Q ^ E := by positivity
            have h1 : (d : ℝ) * (C_conj + C_proj) * Q ^ E * (B * L) ≤
                C * Q ^ E * (B ^ 2 + B * L) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hBL
                (mul_nonneg hB hL) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 hδ0
  choose Cm hCm Em hEm using hlip_m
  let S := Finset.range (2 * d + 1)
  set C : ℝ := S.sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ Cm
  set E : ℕ := S.sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ Em
  refine ⟨C, (hCm 0).trans (Finset.le_sup' Cm (Finset.mem_range.mpr (by omega))),
    E, fun s Q deg c hc h2 g h F B L hB hL hF_bdd hF_lip ε w ↦ ?_⟩
  have hm_mem : joinQuotDim deg + 1 ∈ S := by
    rw [Finset.mem_range, ← card_joinIdx_eq h2, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_subtype]
    have hle : (Finset.univ.filter fun r : Fin d ↦ 2 ≤ deg r).card ≤ d :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  have hQ1 : 1 ≤ Q := by linarith [hc.2.2.1]
  have hC_le : Cm (joinQuotDim deg + 1) ≤ C := Finset.le_sup' Cm hm_mem
  have hE_le : Em (joinQuotDim deg + 1) ≤ E := Finset.le_sup' Em hm_mem
  have hbase := hEm (joinQuotDim deg + 1) s Q deg c hc h2 rfl g h F B L hB hL hF_bdd hF_lip ε w
  refine hbase.trans ?_
  have hpow : Q ^ Em (joinQuotDim deg + 1) ≤ Q ^ E := pow_le_pow_right₀ hQ1 hE_le
  have hB2 : 0 ≤ B ^ 2 + B * L := by nlinarith [sq_nonneg B, mul_nonneg hB hL]
  have hsum_nn : 0 ≤ ∑ a : Fin (joinQuotDim deg + 1), |ε a| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCm_nn : 0 ≤ Cm (joinQuotDim deg + 1) := by linarith [hCm (joinQuotDim deg + 1)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hC_le hpow (by positivity) (hCm_nn.trans hC_le)) hB2) hsum_nn

/-! ### Section 6: Horizontal Character Decomposition and Exact BCH Formula -/

/-- Diagonal component $\xi \in \mathbb{Z}^d$ of a joining character $k^\square$. -/
noncomputable def joinCharXi {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (k_sq : Fin (joinQuotDim deg + 1) → ℤ) : Fin d → ℤ :=
  fun r ↦ k_sq ((joinEquiv deg h2).symm (Sum.inl r))

/-- Left-branch component $m \in \mathbb{Z}^d$ (vanishing on degree-$1$ coordinates) of a
joining character $k^\square$. -/
noncomputable def joinCharM {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (k_sq : Fin (joinQuotDim deg + 1) → ℤ) : Fin d → ℤ :=
  fun r ↦ if hr : 2 ≤ deg r then k_sq ((joinEquiv deg h2).symm (Sum.inr ⟨r, hr⟩)) else 0

/-- Skew-symmetric bilinear form $B_m(i, j) = \sum_r m_r c_{i,j}^r$ induced by $m$. -/
noncomputable def joinBilinearB {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (m : Fin d → ℤ) (i j : Fin d) : ℝ :=
  ∑ r : Fin d, (m r : ℝ) * c i j r

@[simp] theorem joinCharXi_apply {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (k_sq : Fin (joinQuotDim deg + 1) → ℤ) (r : Fin d) :
    joinCharXi deg h2 k_sq r = k_sq ((joinEquiv deg h2).symm (Sum.inl r)) := rfl

@[simp] theorem joinCharM_apply {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (k_sq : Fin (joinQuotDim deg + 1) → ℤ) (r : Fin d) :
    joinCharM deg h2 k_sq r =
      if hr : 2 ≤ deg r then k_sq ((joinEquiv deg h2).symm (Sum.inr ⟨r, hr⟩)) else 0 := rfl

theorem joinBilinearB_def {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (m : Fin d → ℤ) (i j : Fin d) :
    joinBilinearB c m i j = ∑ r : Fin d, (m r : ℝ) * c i j r := rfl

theorem joinCharM_eq_zero_of_deg_eq_one {d : ℕ} (deg : Fin d → ℕ) (h2 : ∃ r : Fin d, 2 ≤ deg r)
    (k_sq : Fin (joinQuotDim deg + 1) → ℤ) {r : Fin d} (hr : deg r = 1) :
    joinCharM deg h2 k_sq r = 0 := by
  simp [joinCharM, hr]

theorem isCoordHorizChar_joinCharXi {d : ℕ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h2 : ∃ r : Fin d, 2 ≤ deg r)
    {k_sq : Fin (joinQuotDim deg + 1) → ℤ} (hk : IsCoordHorizChar (cJoin deg h2 c) k_sq) :
    IsCoordHorizChar c (joinCharXi deg h2 k_sq) := by
  intro i j
  have h1 := hk ((joinEquiv deg h2).symm (Sum.inl i)) ((joinEquiv deg h2).symm (Sum.inl j))
  rw [← (joinEquiv deg h2).symm.sum_comp] at h1
  rw [Fintype.sum_sum_type] at h1
  have hR0 : ∑ r : {r : Fin d // 2 ≤ deg r},
      (k_sq ((joinEquiv deg h2).symm (Sum.inr r)) : ℝ) *
        cJoin deg h2 c ((joinEquiv deg h2).symm (Sum.inl i))
          ((joinEquiv deg h2).symm (Sum.inl j)) ((joinEquiv deg h2).symm (Sum.inr r)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [cJoin_apply, joinRawStruct_def]
  rw [hR0, add_zero] at h1
  simpa only [cJoin_apply, Equiv.apply_symm_apply, joinRawStruct_def, joinCharXi] using h1

theorem joinBilinearB_skew {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (m : Fin d → ℤ) (i j : Fin d) :
    joinBilinearB c m i j = -joinBilinearB c m j i := by
  simp only [joinBilinearB, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hc.skew i j r]; ring

private lemma sum_subtype_ge_two {d : ℕ} (deg : Fin d → ℕ) (f : Fin d → ℝ)
    (hf0 : ∀ r : Fin d, ¬ (2 ≤ deg r) → f r = 0) :
    ∑ x : {r : Fin d // 2 ≤ deg r}, f x.val = ∑ r : Fin d, f r := by
  rw [← Finset.sum_subtype (p := fun r : Fin d ↦ 2 ≤ deg r)
    (Finset.univ.filter fun r : Fin d ↦ 2 ≤ deg r) (fun r ↦ by simp) f]
  exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun r _ hr ↦
    hf0 r (by simpa using hr)

theorem joinBilinearB_eq_zero_of_ge_two {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {k_sq : Fin (joinQuotDim deg + 1) → ℤ}
    (hk : IsCoordHorizChar (cJoin deg h2 c) k_sq)
    {i j : Fin d} (hij : 2 ≤ deg i ∨ 2 ≤ deg j) :
    joinBilinearB c (joinCharM deg h2 k_sq) i j = 0 := by
  suffices hright : ∀ i j : Fin d, 2 ≤ deg j →
      joinBilinearB c (joinCharM deg h2 k_sq) i j = 0 by
    rcases hij with hi | hj
    · rw [joinBilinearB_skew hc, hright j i hi, neg_zero]
    · exact hright i j hj
  intro i j hj
  have h1 := hk ((joinEquiv deg h2).symm (Sum.inl i)) ((joinEquiv deg h2).symm (Sum.inr ⟨j, hj⟩))
  rw [← (joinEquiv deg h2).symm.sum_comp, Fintype.sum_sum_type] at h1
  have hL0 : ∑ r : Fin d,
      (k_sq ((joinEquiv deg h2).symm (Sum.inl r)) : ℝ) *
        cJoin deg h2 c ((joinEquiv deg h2).symm (Sum.inl i))
          ((joinEquiv deg h2).symm (Sum.inr ⟨j, hj⟩)) ((joinEquiv deg h2).symm (Sum.inl r)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [cJoin_apply, joinRawStruct_def]
  rw [hL0, zero_add] at h1
  simp only [cJoin_apply, Equiv.apply_symm_apply, joinRawStruct_def] at h1
  rw [joinBilinearB, ← h1]
  have hsub_eq : ∑ x : {r : Fin d // 2 ≤ deg r},
      (k_sq ((joinEquiv deg h2).symm (Sum.inr x)) : ℝ) * c i j x.val =
      ∑ x : {r : Fin d // 2 ≤ deg r}, (joinCharM deg h2 k_sq x.val : ℝ) * c i j x.val :=
    Finset.sum_congr rfl fun x _ ↦ by simp [joinCharM, x.property]
  rw [hsub_eq]
  exact (sum_subtype_ge_two deg (fun r ↦ (joinCharM deg h2 k_sq r : ℝ) * c i j r) fun r hr ↦ by
    simp [joinCharM, hr]).symm

theorem joinCharXi_or_joinCharM_ne_zero {d : ℕ} {deg : Fin d → ℕ}
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {k_sq : Fin (joinQuotDim deg + 1) → ℤ} (hne : k_sq ≠ 0) :
    joinCharXi deg h2 k_sq ≠ 0 ∨ joinCharM deg h2 k_sq ≠ 0 := by
  by_contra h
  push Not at h
  apply hne
  funext a
  rw [← (joinEquiv deg h2).symm_apply_apply a]
  cases hq : joinEquiv deg h2 a with
  | inl r => exact congrFun h.1 r
  | inr r =>
    have := congrFun h.2 r.val
    simpa only [joinCharM, r.property, ↓reduceDIte, Pi.zero_apply] using this

theorem sum_mul_bchCoord_of_joinBilinearB {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ}
    (hB0 : ∀ i j : Fin d, (2 ≤ deg i ∨ 2 ≤ deg j) → joinBilinearB c m i j = 0)
    (u v : Fin d → ℝ) :
    ∑ r : Fin d, (m r : ℝ) * bchCoord c u v r =
      ∑ r : Fin d, (m r : ℝ) * u r + ∑ r : Fin d, (m r : ℝ) * v r +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, joinBilinearB c m i j * u i * v j := by
  let Z := bchPoly c u v
  let p : Polynomial ℝ := ∑ r : Fin d, Polynomial.C (m r : ℝ) * Z r
  have hp0 : p.eval 0 = ∑ r : Fin d, (m r : ℝ) * u r := by
    dsimp only [p]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Z, bchPoly_eval_zero]
  have hZ_deg1 : ∀ i : Fin d, deg i = 1 →
      Z i = Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X := by
    intro i hi
    have hder : (Z i).derivative = Polynomial.C (v i) := by
      have hode := bchPoly_ode hc.strict u v i
      have hhi : ∀ k ∈ Finset.range d, 1 ≤ k →
          iterAdPoly c Z k (fun j ↦ (Z j).derivative) i = 0 := by
        intro k _ hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [iterAdPoly_succ, adPoly_def]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have hc0 : c a b i = 0 := by
          by_contra hne
          have hgr := hc.graded a b i hne
          have := (hc.2.2.2.2.1 a).1; have := (hc.2.2.2.2.1 b).1; omega
        simp [hc0]
      have hd1 : 0 ∈ Finset.range d := by have := hc.2.1; exact Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0] at hode
      · simpa [iterAdPoly_zero] using hode
      · intro k hk hne; rw [hhi k hk (Nat.pos_of_ne_zero hne), mul_zero]
      · intro h; exact absurd hd1 h
    refine poly_eq_of_eval_zero_eq_of_derivative_eq ?_ ?_
    · simp [Z, bchPoly_eval_zero]
    · simp [hder]
  have hm_ad (A B : Fin d → Polynomial ℝ) :
      ∑ r : Fin d, Polynomial.C (m r : ℝ) * adPoly c A B r =
        ∑ i : Fin d, ∑ j : Fin d, Polynomial.C (joinBilinearB c m i j) * (A i * B j) := by
    simp only [adPoly_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [joinBilinearB, map_sum, Finset.sum_mul, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_mul]; ring
  have hm_iter_ge2 : ∀ k ≥ 2,
      ∑ r : Fin d, Polynomial.C (m r : ℝ) *
        iterAdPoly c Z k (fun j ↦ (Z j).derivative) r = 0 := by
    intro k hk
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨k2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k1 ≠ 0)
    simp_rw [iterAdPoly_succ]
    rw [hm_ad]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h2j : 2 ≤ deg j
    · simp [hB0 i j (Or.inr h2j)]
    · have h1j : deg j = 1 := by have := (hc.2.2.2.2.1 j).1; omega
      have had0 : adPoly c Z (iterAdPoly c Z k2 (fun l ↦ (Z l).derivative)) j = 0 := by
        rw [adPoly_def]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have hc0 : c a b j = 0 := by
          by_contra hne
          have hgr := hc.graded a b j hne
          have := (hc.2.2.2.2.1 a).1; have := (hc.2.2.2.2.1 b).1; omega
        simp [hc0]
      simp [had0]
  have hm_iter1 : ∑ r : Fin d, Polynomial.C (m r : ℝ) *
      iterAdPoly c Z 1 (fun j ↦ (Z j).derivative) r =
      Polynomial.C (∑ i : Fin d, ∑ j : Fin d, joinBilinearB c m i j * u i * v j) := by
    simp_rw [iterAdPoly_succ, iterAdPoly_zero]
    rw [hm_ad]
    have hskew_sum : ∑ i : Fin d, ∑ j : Fin d,
        Polynomial.C (joinBilinearB c m i j * (v i * v j)) = 0 := by
      have hneg : ∑ i : Fin d, ∑ j : Fin d,
          Polynomial.C (joinBilinearB c m i j * (v i * v j)) =
          -(∑ i : Fin d, ∑ j : Fin d,
            Polynomial.C (joinBilinearB c m i j * (v i * v j))) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [joinBilinearB_skew hc m i j]; simp [mul_comm (v i) (v j)]
      have h2s : (2 : Polynomial ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          Polynomial.C (joinBilinearB c m i j * (v i * v j)) = 0 := by
        linear_combination hneg
      have h2ne : (2 : Polynomial ℝ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h2s).resolve_left h2ne
    have hsplit : ∑ i : Fin d, ∑ j : Fin d,
        Polynomial.C (joinBilinearB c m i j) * (Z i * (Z j).derivative) =
        (∑ i : Fin d, ∑ j : Fin d, Polynomial.C (joinBilinearB c m i j * u i * v j)) +
        Polynomial.X * (∑ i : Fin d, ∑ j : Fin d,
          Polynomial.C (joinBilinearB c m i j * (v i * v j))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : deg i = 1 ∧ deg j = 1
      · rw [hZ_deg1 i h1.1, hZ_deg1 j h1.2]
        simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
          Polynomial.derivative_X, mul_one, zero_mul, zero_add, map_mul]
        ring
      · have hij : 2 ≤ deg i ∨ 2 ≤ deg j := by
          have := (hc.2.2.2.2.1 i).1; have := (hc.2.2.2.2.1 j).1; omega
        simp [hB0 i j hij]
    rw [hsplit, hskew_sum, mul_zero, add_zero]
    simp only [map_sum]
  have hp_der : p.derivative = Polynomial.C (∑ r : Fin d, (m r : ℝ) * v r +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, joinBilinearB c m i j * u i * v j) := by
    have hode_sum : ∑ r : Fin d, Polynomial.C (m r : ℝ) *
        (∑ k ∈ Finset.range d,
          Polynomial.C ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
            iterAdPoly c Z k (fun j ↦ (Z j).derivative) r) =
        Polynomial.C (∑ r : Fin d, (m r : ℝ) * v r) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hode := bchPoly_ode hc.strict u v r
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at hode
      rw [hode, ← map_mul]
    rw [Finset.sum_congr rfl (fun r _ ↦ Finset.mul_sum _ _ _), Finset.sum_comm] at hode_sum
    have hrearr : ∀ k ∈ Finset.range d,
        ∑ r : Fin d, Polynomial.C (m r : ℝ) *
          (Polynomial.C ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
            iterAdPoly c Z k (fun j ↦ (Z j).derivative) r) =
        Polynomial.C ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
          ∑ r : Fin d, Polynomial.C (m r : ℝ) *
            iterAdPoly c Z k (fun j ↦ (Z j).derivative) r := by
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [Finset.sum_congr rfl hrearr] at hode_sum
    have hpd : p.derivative = ∑ r : Fin d, Polynomial.C (m r : ℝ) * (Z r).derivative := by
      simp only [p, Polynomial.derivative_sum, Polynomial.derivative_C_mul]
    by_cases hd1 : d = 1
    · have h0_mem : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0] at hode_sum
      · simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, map_one,
          one_mul, iterAdPoly_zero] at hode_sum
        have hB_all : ∀ i j : Fin d, joinBilinearB c m i j = 0 := by
          intro i j
          have heq : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          subst heq
          have := joinBilinearB_skew hc m i i; linarith
        rw [hpd, hode_sum]
        simp [hB_all]
      · intro k hk hne; rw [Finset.mem_range] at hk; omega
      · intro h; exact absurd h0_mem h
    · have hd2 : 2 ≤ d := by have := hc.2.1; omega
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range d := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub] at hode_sum
      · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hode_sum
        have hfac2 : (((1 + 1).factorial : ℕ) : ℝ) = 2 := by norm_num
        simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, map_one,
          one_mul, iterAdPoly_zero, pow_one, hfac2] at hode_sum
        rw [hm_iter1, ← hpd] at hode_sum
        have hhalf : Polynomial.C ((-1 : ℝ) / 2) *
            Polynomial.C (∑ i : Fin d, ∑ j : Fin d, joinBilinearB c m i j * u i * v j) =
            -Polynomial.C ((1 / 2 : ℝ) *
              ∑ i : Fin d, ∑ j : Fin d, joinBilinearB c m i j * u i * v j) := by
          rw [← map_mul, ← map_neg]; congr 1; ring
        rw [hhalf, ← sub_eq_add_neg, sub_eq_iff_eq_add, ← map_add] at hode_sum
        exact hode_sum
      · intro k hk hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hm_iter_ge2 k (by omega), mul_zero]
  have hp_eq : p = Polynomial.C (∑ r : Fin d, (m r : ℝ) * u r) +
      Polynomial.C (∑ r : Fin d, (m r : ℝ) * v r +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, joinBilinearB c m i j * u i * v j) *
          Polynomial.X :=
    poly_eq_of_eval_zero_eq_of_derivative_eq
      (by rw [hp0, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        mul_zero, add_zero])
      (by simp [hp_der])
  have hev1 := congrArg (Polynomial.evalRingHom (1 : ℝ)) hp_eq
  have hlhs : Polynomial.evalRingHom (1 : ℝ) p = ∑ r : Fin d, (m r : ℝ) * bchCoord c u v r := by
    dsimp only [p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Z, bchCoord_def]
  rw [hlhs] at hev1
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, mul_one, add_assoc] using hev1

theorem sum_mul_malcevToExp_of_joinBilinearB {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ}
    (hB0 : ∀ i j : Fin d, (2 ≤ deg i ∨ 2 ≤ deg j) → joinBilinearB c m i j = 0)
    (x : Fin d → ℝ) :
    ∑ r : Fin d, (m r : ℝ) * malcevToExp c x r =
      ∑ r : Fin d, (m r : ℝ) * x r +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          if i < j then joinBilinearB c m i j * x i * x j else 0 := by
  have haux_deg1 : ∀ k ≤ d, ∀ i : Fin d, deg i = 1 →
      malcevToExpAux c x k i = if i.val < k then x i else 0 := by
    intro k
    induction k with
    | zero => intro _ i _; simp [malcevToExpAux_zero]
    | succ k ih =>
      intro hk i hi
      have hklt : k < d := hk
      rw [malcevToExpAux_succ]
      simp only [hklt, ↓reduceDIte]
      have hchar : IsCoordHorizChar c (Pi.single i (1 : ℤ)) :=
        isCoordHorizChar_of_deg_eq_one hc fun l hl ↦ by
          by_cases h : l = i
          · subst h; exact hi
          · exact absurd (Pi.single_eq_of_ne h 1) hl
      have hbch := sum_mul_bchCoord_of_isCoordHorizChar hc.strict hchar
        (malcevToExpAux c x k) (Pi.single ⟨k, hklt⟩ (x ⟨k, hklt⟩))
      have heval (v : Fin d → ℝ) :
          ∑ l : Fin d, ((Pi.single i (1 : ℤ) : Fin d → ℤ) l : ℝ) * v l = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Algebra.algebraMap_self, RingHom.id_apply, heval] at hbch
      rw [hbch, ih (Nat.le_of_lt hklt) i hi]
      by_cases hlt : i.val < k
      · have hne : i ≠ ⟨k, hklt⟩ := fun h ↦ by have : i.val = k := congrArg Fin.val h; omega
        simp [hlt, Nat.lt_succ_of_lt hlt, Pi.single_eq_of_ne hne]
      · by_cases heq : i.val = k
        · have hfi : i = ⟨k, hklt⟩ := Fin.ext heq
          subst hfi
          simp
        · have hne : i ≠ ⟨k, hklt⟩ := fun h ↦ heq (congrArg Fin.val h)
          have hnot : ¬ (i.val < k + 1) := by omega
          simp [hlt, hnot, Pi.single_eq_of_ne hne]
  have hstep : ∀ k ≤ d,
      ∑ r : Fin d, (m r : ℝ) * malcevToExpAux c x k r =
        (∑ r : Fin d, if r.val < k then (m r : ℝ) * x r else 0) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          if i < j ∧ j.val < k then joinBilinearB c m i j * x i * x j else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [malcevToExpAux_zero]
    | succ k ih =>
      intro hk
      have hklt : k < d := hk
      let j₀ : Fin d := ⟨k, hklt⟩
      rw [malcevToExpAux_succ]
      simp only [hklt, ↓reduceDIte]
      rw [sum_mul_bchCoord_of_joinBilinearB hc hB0, ih (Nat.le_of_lt hklt)]
      have hterm1 : ∑ r : Fin d, (m r : ℝ) * (Pi.single j₀ (x j₀) : Fin d → ℝ) r =
          (m j₀ : ℝ) * x j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm2 : ∑ i : Fin d, ∑ j : Fin d,
          joinBilinearB c m i j * malcevToExpAux c x k i *
            (Pi.single j₀ (x j₀) : Fin d → ℝ) j =
          ∑ i : Fin d, if i < j₀ then joinBilinearB c m i j₀ * x i * x j₀ else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single j₀]
        · rw [Pi.single_eq_same]
          by_cases h1i : deg i = 1
          · rw [haux_deg1 k (Nat.le_of_lt hklt) i h1i]
            by_cases hlt : i.val < k
            · have hfin : i < j₀ := hlt
              simp [hlt, hfin]
            · have hfin : ¬ (i < j₀) := hlt
              simp [hlt, hfin]
          · have h2i : 2 ≤ deg i := by have := (hc.2.2.2.2.1 i).1; omega
            simp [hB0 i j₀ (Or.inl h2i)]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm1, hterm2]
      have hlin_split : (∑ r : Fin d, if r.val < k + 1 then (m r : ℝ) * x r else 0) =
          (∑ r : Fin d, if r.val < k then (m r : ℝ) * x r else 0) + (m j₀ : ℝ) * x j₀ := by
        have hsing : (m j₀ : ℝ) * x j₀ = ∑ r : Fin d, if r = j₀ then (m r : ℝ) * x r else 0 := by
          simp
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hlt : r.val < k
        · have hne : r ≠ j₀ := fun h ↦ by have : r.val = k := congrArg Fin.val h; omega
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : r = j₀
          · subst heq; simp [j₀]
          · have hnot : ¬ (r.val < k + 1) := by
              have : r.val ≠ k := fun h ↦ heq (Fin.ext h)
              omega
            simp [hlt, hnot, heq]
      have hquad_split : (∑ i : Fin d, ∑ j : Fin d,
          if i < j ∧ j.val < k + 1 then joinBilinearB c m i j * x i * x j else 0) =
          (∑ i : Fin d, ∑ j : Fin d,
            if i < j ∧ j.val < k then joinBilinearB c m i j * x i * x j else 0) +
          ∑ i : Fin d, if i < j₀ then joinBilinearB c m i j₀ * x i * x j₀ else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsing : (if i < j₀ then joinBilinearB c m i j₀ * x i * x j₀ else 0) =
            ∑ j : Fin d, if j = j₀ ∧ i < j then joinBilinearB c m i j * x i * x j else 0 := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : j.val < k
        · have hne : j ≠ j₀ := fun h ↦ by have : j.val = k := congrArg Fin.val h; omega
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : j = j₀
          · subst heq; simp [j₀]
          · have hnot : ¬ (j.val < k + 1) := by
              have : j.val ≠ k := fun h ↦ heq (Fin.ext h)
              omega
            simp [hlt, hnot, heq]
      rw [hlin_split, hquad_split]; ring
  have hfull := hstep d le_rfl
  rw [malcevToExp_def, hfull]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]

/-- Exact formula for a joining horizontal character evaluated along $g_h^\square(n)$,
up to an $n$-independent constant `c0`. -/
theorem exists_const_sum_kJoin_gJoinSeq {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {g : ℤ → Fin d → ℝ}
    (hg : IsCoordPolySeq deg c g) (hg0 : g 0 = 0)
    {k_sq : Fin (joinQuotDim deg + 1) → ℤ} (hk : IsCoordHorizChar (cJoin deg h2 c) k_sq)
    (h : ℤ) :
    ∃ c0 : ℝ, ∀ n : ℤ,
      ∑ a : Fin (joinQuotDim deg + 1), (k_sq a : ℝ) * gJoinSeq deg h2 c g h n a =
        ∑ r : Fin d, (joinCharXi deg h2 k_sq r : ℝ) * g n r +
        ∑ r : Fin d, (joinCharM deg h2 k_sq r : ℝ) * (g (n + h) r - g n r) +
        (n : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          joinBilinearB c (joinCharM deg h2 k_sq) i j * g 1 i *
            Int.fract ((h : ℝ) * g 1 j)) +
        (n : ℝ) * (h : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          if i < j then joinBilinearB c (joinCharM deg h2 k_sq) i j * g 1 i * g 1 j else 0) +
        c0 := by
  have hcJ := hc.join h2
  let ξ := joinCharXi deg h2 k_sq
  let m := joinCharM deg h2 k_sq
  let B := joinBilinearB c m
  have hξ : IsCoordHorizChar c ξ := isCoordHorizChar_joinCharXi h2 hk
  have hB0 : ∀ i j : Fin d, (2 ≤ deg i ∨ 2 ≤ deg j) → B i j = 0 :=
    fun i j hij ↦ joinBilinearB_eq_zero_of_ge_two hc h2 hk hij
  let a0 := malcevModInt c (g h)
  let γh : Fin d → ℝ := fun i ↦ (malcevRightFloor c (g h) i : ℝ)
  have hfract (j : Fin d) (hj : deg j = 1) : a0 j = Int.fract ((h : ℝ) * g 1 j) := by
    have h1 := malcevModInt_eq_fract hc.strict (g h) j
    have hrem : malcevMul c (truncFin j (g h))
        (fun i ↦ (malcevRightFloorAux c (g h) j.val i : ℝ)) j = 0 := by
      rw [malcevMul_eq_add_of_deg_eq_one hc _ _ hj, truncFin_apply_of_le le_rfl,
        malcevRightFloorAux_eq_zero_of_le c (g h) le_rfl, Int.cast_zero, add_zero]
    rw [hrem, add_zero, coordPolySeq_deg_one_eq_mul hc hg hg0 hj h, mul_comm] at h1
    exact h1
  have hγ_deg1 (j : Fin d) (hj : deg j = 1) : γh j = a0 j - g 1 j * (h : ℝ) := by
    have h1 : a0 j = g h j + γh j := by
      dsimp only [a0, γh]
      rw [malcevModInt_def, malcevMul_eq_add_of_deg_eq_one hc _ _ hj]
    rw [coordPolySeq_deg_one_eq_mul hc hg hg0 hj h] at h1
    linarith
  have hB_sym0 (v : Fin d → ℝ) : ∑ i : Fin d, ∑ j : Fin d, B i j * v i * v j = 0 := by
    have hneg : ∑ i : Fin d, ∑ j : Fin d, B i j * v i * v j =
        -(∑ i : Fin d, ∑ j : Fin d, B i j * v i * v j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [B]; rw [joinBilinearB_skew hc m i j]; ring
    linarith
  let c0 : ℝ :=
    -(∑ r : Fin d, (m r : ℝ) * malcevToExp c a0 r) +
    (∑ r : Fin d, (m r : ℝ) * malcevToExp c γh r) +
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, B i j * (g 1 i * (h : ℝ)) * γh j +
    (1 / 2 : ℝ) * (h : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
      if i < j then B i j * g 1 i * g 1 j else 0
  refine ⟨c0, fun n ↦ ?_⟩
  have hksq_exp : ∑ a : Fin (joinQuotDim deg + 1),
      (k_sq a : ℝ) * malcevToExp (cJoin deg h2 c) (gJoinSeq deg h2 c g h n) a =
      ∑ a : Fin (joinQuotDim deg + 1), (k_sq a : ℝ) * gJoinSeq deg h2 c g h n a := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      sum_mul_malcevToExp_of_isCoordHorizChar hcJ.strict hk (gJoinSeq deg h2 c g h n)
  rw [← hksq_exp, gJoinSeq, joinLift_def, malcevToExp_expToMalcev hcJ.strict,
    ← (joinEquiv deg h2).symm.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.apply_symm_apply]
  have hL_sum : ∑ r : Fin d, (k_sq ((joinEquiv deg h2).symm (Sum.inl r)) : ℝ) *
      malcevToExp c (g n) r = ∑ r : Fin d, (ξ r : ℝ) * g n r := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, ξ, joinCharXi] using
      sum_mul_malcevToExp_of_isCoordHorizChar hc.strict hξ (g n)
  have hR_sum : ∑ r : {r : Fin d // 2 ≤ deg r},
      (k_sq ((joinEquiv deg h2).symm (Sum.inr r)) : ℝ) *
        (malcevToExp c (vdcLeftSeq c g h n) r.val - malcevToExp c (g n) r.val) =
      ∑ r : Fin d, (m r : ℝ) * malcevToExp c (vdcLeftSeq c g h n) r -
        ∑ r : Fin d, (m r : ℝ) * malcevToExp c (g n) r := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    have hsub_eq : ∑ r : {r : Fin d // 2 ≤ deg r},
        (k_sq ((joinEquiv deg h2).symm (Sum.inr r)) : ℝ) *
          (malcevToExp c (vdcLeftSeq c g h n) r.val - malcevToExp c (g n) r.val) =
        ∑ r : {r : Fin d // 2 ≤ deg r},
          (m r.val : ℝ) * (malcevToExp c (vdcLeftSeq c g h n) r.val - malcevToExp c (g n) r.val) :=
      Finset.sum_congr rfl fun r _ ↦ by simp [m, r.property]
    rw [hsub_eq]
    exact sum_subtype_ge_two deg
      (fun r ↦ (m r : ℝ) * (malcevToExp c (vdcLeftSeq c g h n) r - malcevToExp c (g n) r))
      fun r hr ↦ by simp [m, hr]
  rw [hL_sum, hR_sum]
  have hvdc_exp : malcevToExp c (vdcLeftSeq c g h n) =
      bchCoord c (-malcevToExp c a0)
        (bchCoord c (malcevToExp c (g (n + h))) (malcevToExp c γh)) := by
    rw [vdcLeftSeq, malcevMul_def, malcevMul_def, malcevInv_def,
      malcevToExp_expToMalcev hc.strict, malcevToExp_expToMalcev hc.strict,
      malcevToExp_expToMalcev hc.strict]
  rw [hvdc_exp, sum_mul_bchCoord_of_joinBilinearB hc hB0,
    sum_mul_bchCoord_of_joinBilinearB hc hB0]
  have hneg_a0 : ∑ r : Fin d, (m r : ℝ) * (-malcevToExp c a0) r =
      -(∑ r : Fin d, (m r : ℝ) * malcevToExp c a0 r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by simp
  rw [hneg_a0]
  have hB1 : ∑ i : Fin d, ∑ j : Fin d,
      B i j * malcevToExp c (g (n + h)) i * malcevToExp c γh j =
      (n : ℝ) * ∑ i : Fin d, ∑ j : Fin d, B i j * g 1 i * a0 j +
        ∑ i : Fin d, ∑ j : Fin d, B i j * (g 1 i * (h : ℝ)) * γh j := by
    have hsplit : ∑ i : Fin d, ∑ j : Fin d,
        B i j * malcevToExp c (g (n + h)) i * malcevToExp c γh j =
        (n : ℝ) * (∑ i : Fin d, ∑ j : Fin d, B i j * g 1 i * a0 j) -
        (n : ℝ) * (h : ℝ) * (∑ i : Fin d, ∑ j : Fin d, B i j * g 1 i * g 1 j) +
        ∑ i : Fin d, ∑ j : Fin d, B i j * (g 1 i * (h : ℝ)) * γh j := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : deg i = 1 ∧ deg j = 1
      · rw [malcevToExp_eq_self_of_deg_eq_one hc _ h1.1,
          malcevToExp_eq_self_of_deg_eq_one hc _ h1.2,
          coordPolySeq_deg_one_eq_mul hc hg hg0 h1.1 (n + h), hγ_deg1 j h1.2]
        push_cast; ring
      · have hij : 2 ≤ deg i ∨ 2 ≤ deg j := by
          have := (hc.2.2.2.2.1 i).1; have := (hc.2.2.2.2.1 j).1; omega
        simp [hB0 i j hij]
    rw [hsplit, hB_sym0 (g 1), mul_zero, sub_zero]
  have hB2 : ∑ i : Fin d, ∑ j : Fin d,
      B i j * (-malcevToExp c a0) i *
        bchCoord c (malcevToExp c (g (n + h))) (malcevToExp c γh) j =
      (n : ℝ) * ∑ i : Fin d, ∑ j : Fin d, B i j * g 1 i * a0 j := by
    have hswap : ∑ i : Fin d, ∑ j : Fin d,
        B i j * (-malcevToExp c a0) i *
          bchCoord c (malcevToExp c (g (n + h))) (malcevToExp c γh) j =
        (n : ℝ) * (∑ i : Fin d, ∑ j : Fin d, B i j * g 1 i * a0 j) -
        ∑ i : Fin d, ∑ j : Fin d, B i j * a0 i * a0 j := by
      have hterm : ∑ i : Fin d, ∑ j : Fin d,
          B i j * (-malcevToExp c a0) i *
            bchCoord c (malcevToExp c (g (n + h))) (malcevToExp c γh) j =
          (n : ℝ) * (∑ i : Fin d, ∑ j : Fin d, B i j * (-a0 i) * g 1 j) -
          ∑ i : Fin d, ∑ j : Fin d, B i j * a0 i * a0 j := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : deg i = 1 ∧ deg j = 1
        · have hbch_j : bchCoord c (malcevToExp c (g (n + h))) (malcevToExp c γh) j =
              g 1 j * (n : ℝ) + a0 j := by
            have hchar : IsCoordHorizChar c (Pi.single j (1 : ℤ)) :=
              isCoordHorizChar_of_deg_eq_one hc fun l hl ↦ by
                by_cases h : l = j
                · subst h; exact h1.2
                · exact absurd (Pi.single_eq_of_ne h 1) hl
            have hs1 := sum_mul_bchCoord_of_isCoordHorizChar hc.strict hchar
              (malcevToExp c (g (n + h))) (malcevToExp c γh)
            have heval (v : Fin d → ℝ) :
                ∑ l : Fin d, ((Pi.single j (1 : ℤ) : Fin d → ℤ) l : ℝ) * v l = v j := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro l _ hl; simp [Pi.single_eq_of_ne hl]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp only [Algebra.algebraMap_self, RingHom.id_apply, heval] at hs1
            rw [hs1, malcevToExp_eq_self_of_deg_eq_one hc _ h1.2,
              malcevToExp_eq_self_of_deg_eq_one hc _ h1.2,
              coordPolySeq_deg_one_eq_mul hc hg hg0 h1.2 (n + h), hγ_deg1 j h1.2]
            push_cast; ring
          rw [Pi.neg_apply, malcevToExp_eq_self_of_deg_eq_one hc _ h1.1, hbch_j]
          ring
        · have hij : 2 ≤ deg i ∨ 2 ≤ deg j := by
            have := (hc.2.2.2.2.1 i).1; have := (hc.2.2.2.2.1 j).1; omega
          simp [hB0 i j hij]
      rw [hterm]
      congr 1; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [B]; rw [joinBilinearB_skew hc m j i]; ring
    rw [hswap, hB_sym0 a0, sub_zero]
  have hfract_sum : ∑ i : Fin d, ∑ j : Fin d, B i j * g 1 i * a0 j =
      ∑ i : Fin d, ∑ j : Fin d, B i j * g 1 i * Int.fract ((h : ℝ) * g 1 j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : deg i = 1 ∧ deg j = 1
    · rw [hfract j h1.2]
    · have hij : 2 ≤ deg i ∨ 2 ≤ deg j := by
        have := (hc.2.2.2.2.1 i).1; have := (hc.2.2.2.2.1 j).1; omega
      simp [hB0 i j hij]
  have hquad_diff : (∑ r : Fin d, (m r : ℝ) * malcevToExp c (g (n + h)) r) -
      (∑ r : Fin d, (m r : ℝ) * malcevToExp c (g n) r) =
      (∑ r : Fin d, (m r : ℝ) * (g (n + h) r - g n r)) +
      (n : ℝ) * (h : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        if i < j then B i j * g 1 i * g 1 j else 0) +
      (1 / 2 : ℝ) * (h : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d,
        if i < j then B i j * g 1 i * g 1 j else 0) := by
    rw [sum_mul_malcevToExp_of_joinBilinearB hc hB0 (g (n + h)),
      sum_mul_malcevToExp_of_joinBilinearB hc hB0 (g n)]
    have hlin_sub : (∑ r : Fin d, (m r : ℝ) * g (n + h) r) -
        (∑ r : Fin d, (m r : ℝ) * g n r) =
        ∑ r : Fin d, (m r : ℝ) * (g (n + h) r - g n r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hq_sub : (∑ i : Fin d, ∑ j : Fin d,
          if i < j then B i j * g (n + h) i * g (n + h) j else 0) -
        (∑ i : Fin d, ∑ j : Fin d,
          if i < j then B i j * g n i * g n j else 0) =
        (2 * (n : ℝ) * (h : ℝ) + (h : ℝ) ^ 2) *
          ∑ i : Fin d, ∑ j : Fin d, if i < j then B i j * g 1 i * g 1 j else 0 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · by_cases h1 : deg i = 1 ∧ deg j = 1
        · rw [coordPolySeq_deg_one_eq_mul hc hg hg0 h1.1 (n + h),
            coordPolySeq_deg_one_eq_mul hc hg hg0 h1.2 (n + h),
            coordPolySeq_deg_one_eq_mul hc hg hg0 h1.1 n,
            coordPolySeq_deg_one_eq_mul hc hg hg0 h1.2 n]
          push_cast; ring
        · have h2ij : 2 ≤ deg i ∨ 2 ≤ deg j := by
            have := (hc.2.2.2.2.1 i).1; have := (hc.2.2.2.2.1 j).1; omega
          simp [hB0 i j h2ij]
      · simp
    linarith
  rw [hB1, hB2, hfract_sum]
  dsimp only [c0]
  linarith

end QuotientGroup
