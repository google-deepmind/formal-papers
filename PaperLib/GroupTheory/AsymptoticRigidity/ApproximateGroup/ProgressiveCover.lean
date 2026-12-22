module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.ProgressiveStep

/-!
# Progressive Basis Construction (Pass 2: Small-Ball Covering and Injectivity)

This module completes Pass 2 of the Breuillard–Green–Tao progressive basis construction inside a
nilpotent Gleason ball quotient
`Q_n = gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ`.

Starting from a full-rank `ProgressiveStage F ρ d` (`d = Module.finrank ℝ (LieSpace M.D)`):
* `Group.exists_maximal_separated_cover`: greedy maximal separated net in a finite Gleason ball of
  `Q_n`, whose cardinality is bounded by `FiniteGleasonFrame.exists_separated_card_bound`.
* `Group.ProgressiveStage.exists_tail_cover`: inductive covering of
  `{q ∈ Q_n | ν(q) < ν(w j_m)}` by `O(1)` translates of the tail progression `tailGen uq j_m`
  (`m < d`).
* `Group.ProgressiveStage.exists_ball_cover`: top-level covering of `{q ∈ Q_n | ν(q) < η_cov}`
  by `O(1)` translates of `noncommProgression uq (fun i ↦ η / ν(u i n))` for any `η > 0`.
* `Group.FiniteGleasonFrame.exists_progressive_basis_cover`: unified Pass 1 + Pass 2 + Trotter
  box injectivity output ready for coset nilprogression normal-form extraction.
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

section ProgressiveCoverHelpers

variable {G : Type*} [Group G]

/-- Re-indexing a noncommutative progression along an injective map `f : Fin r₁ → Fin r₂`
embeds it into the target progression when scales dominate. -/
theorem noncommProgression_reidx_subset {r₁ r₂ : ℕ} {u₁ : Fin r₁ → G}
    {u₂ : Fin r₂ → G} {N₁ : Fin r₁ → ℝ} {N₂ : Fin r₂ → ℝ}
    (f : Fin r₁ → Fin r₂) (hf : Function.Injective f) (hu : ∀ i, u₂ (f i) = u₁ i)
    (hN₂ : ∀ j, 0 ≤ N₂ j) (hN : ∀ i, N₁ i ≤ N₂ (f i)) :
    noncommProgression u₁ N₁ ⊆ noncommProgression u₂ N₂ := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w.map fun p ↦ (f p.1, p.2), fun j ↦ ?_, ?_⟩
  · by_cases hmem : ∃ i : Fin r₁, f i = j
    · obtain ⟨i, rfl⟩ := hmem
      have hcnt : ((w.map fun p ↦ (f p.1, p.2)).countP fun p ↦ p.1 == f i) =
          w.countP (fun p ↦ p.1 == i) := by
        rw [List.countP_map]
        refine List.countP_congr fun p _ ↦ ?_
        simp only [Function.comp_apply, beq_iff_eq]
        exact ⟨fun h ↦ hf h, fun h ↦ congrArg f h⟩
      rw [hcnt]
      exact (hw i).trans (Int.floor_mono (hN i))
    · have hcnt : ((w.map fun p ↦ (f p.1, p.2)).countP fun p ↦ p.1 == j) = 0 := by
        rw [List.countP_map, List.countP_eq_zero]
        intro p _
        simp only [Function.comp_apply, beq_iff_eq]
        exact fun h ↦ hmem ⟨p.1, h⟩
      rw [hcnt, Nat.cast_zero]
      exact Int.floor_nonneg.mpr (hN₂ j)
  · clear hw
    induction w with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, evalSignedWord_cons, ih]
      congr 1
      cases hd.2 <;> simp [signedGen_true, signedGen_false, hu]

/-- Greedy maximal `r_rad`-separated net in the open Gleason ball `{q ∈ Q | ν(q) < R_rad}`:
every finite separated-cardinality bound in `G` yields a covering net of cardinality `≤ M_pig`
in `Q`. -/
theorem exists_maximal_separated_cover {B : Set G} (hBfin : B.Finite) (hBinv : B⁻¹ = B)
    {δ ρ r_rad R_rad : ℝ} (hρδ : ρ ≤ δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B)
    [(gleasonCoreIn B hBinv ρ).Normal]
    (hr : 0 < r_rad) (hRρ : R_rad ≤ ρ) {M_pig : ℕ}
    (hcard : ∀ A : Finset G,
      (∀ a ∈ A, gleasonNorm B a ≤ R_rad) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r_rad ≤ gleasonNorm B (a⁻¹ * b)) →
      A.card ≤ M_pig) :
    ∃ F_sep : Finset (gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ),
      F_sep.card ≤ M_pig ∧
      ∀ q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ,
        quotGleasonNorm B hBinv ρ q < R_rad →
        ∃ f ∈ F_sep, quotGleasonNorm B hBinv ρ (f⁻¹ * q) < r_rad := by
  classical
  let Q := gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ
  let U : Set Q := {q : Q | quotGleasonNorm B hBinv ρ q < R_rad}
  have hUfin : U.Finite :=
    (finite_quotGleasonBall hBfin hBinv hρδ hδ).subset fun _ hq ↦ lt_of_lt_of_le hq hRρ
  let Ufin : Finset Q := hUfin.toFinset
  let Coll : Finset (Finset Q) :=
    Ufin.powerset.filter fun A ↦
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r_rad ≤ quotGleasonNorm B hBinv ρ (a⁻¹ * b)
  have hempty : (∅ : Finset Q) ∈ Coll := by
    simp [Coll]
  obtain ⟨F_sep, hF_mem, hF_max⟩ :=
    Finset.exists_max_image Coll Finset.card ⟨∅, hempty⟩
  have hF_sub : F_sep ⊆ Ufin := Finset.mem_powerset.mp (Finset.mem_filter.mp hF_mem).1
  have hF_sep : ∀ a ∈ F_sep, ∀ b ∈ F_sep, a ≠ b →
      r_rad ≤ quotGleasonNorm B hBinv ρ (a⁻¹ * b) := (Finset.mem_filter.mp hF_mem).2
  refine ⟨F_sep, ?_, ?_⟩
  · let gRep : Q → gleasonBallSubgroup B ρ := fun q ↦
      Classical.choose (QuotientGroup.mk_surjective q)
    have hgRep : ∀ q : Q, QuotientGroup.mk (gRep q) = q := fun q ↦
      Classical.choose_spec (QuotientGroup.mk_surjective q)
    let rep : Q → G := fun q ↦ (gRep q).val
    have hrep_inj : Function.Injective rep := by
      intro a b hab
      have hsub : gRep a = gRep b := Subtype.ext hab
      rw [← hgRep a, ← hgRep b, hsub]
    have hrep_norm : ∀ q : Q, gleasonNorm B (rep q) = quotGleasonNorm B hBinv ρ q := fun q ↦ by
      calc gleasonNorm B (rep q) = quotGleasonNorm B hBinv ρ (QuotientGroup.mk (gRep q)) := rfl
        _ = quotGleasonNorm B hBinv ρ q := by rw [hgRep q]
    have hrep_diff : ∀ a b : Q,
        gleasonNorm B ((rep a)⁻¹ * rep b) =
          quotGleasonNorm B hBinv ρ (a⁻¹ * b) := fun a b ↦ by
      have hmk : QuotientGroup.mk ((gRep a)⁻¹ * gRep b) = a⁻¹ * b := by
        let π := QuotientGroup.mk' (gleasonCoreIn B hBinv ρ)
        change π ((gRep a)⁻¹ * gRep b) = a⁻¹ * b
        rw [map_mul, map_inv]
        exact congrArg₂ (fun x y ↦ x⁻¹ * y) (hgRep a) (hgRep b)
      rw [← hmk, quotGleasonNorm_mk]
      rfl
    let A_G : Finset G := F_sep.image rep
    have hcard_eq : A_G.card = F_sep.card :=
      Finset.card_image_of_injective F_sep hrep_inj
    rw [← hcard_eq]
    refine hcard A_G ?_ ?_
    · intro x hx
      obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hx
      rw [hrep_norm]
      exact le_of_lt (hUfin.mem_toFinset.mp (hF_sub hqF))
    · intro x hx y hy hxy
      obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hbF, rfl⟩ := Finset.mem_image.mp hy
      rw [hrep_diff]
      exact hF_sep a haF b hbF (fun hab ↦ hxy (congrArg rep hab))
  · intro q hqU
    by_contra hnot
    push Not at hnot
    have hq_not_F : q ∉ F_sep := by
      intro hqF
      have h0 := hnot q hqF
      rw [inv_mul_cancel, quotGleasonNorm_one] at h0
      linarith
    have hins_mem : insert q F_sep ∈ Coll := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact hUfin.mem_toFinset.mpr hqU
        · exact hF_sub hxF
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with haq | haF <;>
          rcases Finset.mem_insert.mp hb with hbq | hbF
        · exact False.elim (hab (haq.trans hbq.symm))
        · rw [haq]
          have heq : q⁻¹ * b = (b⁻¹ * q)⁻¹ := by group
          rw [heq, quotGleasonNorm_inv]
          exact hnot b hbF
        · rw [hbq]
          exact hnot a haF
        · exact hF_sep a haF b hbF hab
    have hle := hF_max (insert q F_sep) hins_mem
    rw [Finset.card_insert_of_notMem hq_not_F] at hle
    omega

end ProgressiveCoverHelpers

/-! ### Pass 2 Inductive Covering of Tail and Full Gleason Balls -/

section PassTwoCover

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

private lemma tailIdx_injective {d : ℕ} (j₀ : Fin d) :
    Function.Injective (tailIdx j₀) := by
  intro a b hab
  apply Fin.ext
  have h := congrArg Fin.val hab
  simp only [val_tailIdx] at h
  omega

private lemma tailIdx_tailIdx_eq {d : ℕ} (j₀ : Fin d)
    (j' : Fin (d - (j₀.val + 1)))
    (l : Fin (d - ((tailIdx j₀ j').val + 1))) :
    tailIdx (tailIdx j₀ j') l =
      tailIdx j₀ (tailIdx j' (l.cast (by simp only [val_tailIdx]; omega))) := by
  apply Fin.ext
  simp only [val_tailIdx]
  change (j₀.val + 1 + j'.val) + 1 + l.val = j₀.val + 1 + (j'.val + 1 + l.val)
  omega

/-- Restriction of a `ProgressiveStage`'s raw upper-triangularity to any tail sub-tuple
`tailGen st.u j₀`. -/
lemma ProgressiveStage.tail_raw {F : FiniteGleasonFrame S} {ρ : ℝ} {d : ℕ}
    (st : ProgressiveStage F ρ d) (hρ_pos : 0 < ρ) (j₀ : Fin d) :
    ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_sub : ∀ l : Fin (d - (j₀.val + 1)),
          st.u (tailIdx j₀ l) n ∈ gleasonBallSubgroup (S.B n) ρ),
        ∀ i' j' : Fin (d - (j₀.val + 1)), i' < j' → ∀ b₁ b₂ : Bool,
          ⁅signedGen (QuotientGroup.mk ⟨st.u (tailIdx j₀ i') n, hu_sub i'⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₁,
            signedGen (QuotientGroup.mk ⟨st.u (tailIdx j₀ j') n, hu_sub j'⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₂⁆ ∈
            noncommProgression
              (tailGen (fun l ↦ (QuotientGroup.mk ⟨st.u (tailIdx j₀ l) n, hu_sub l⟩ :
                gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j')
              (fun m ↦ st.cRaw * gleasonNorm (S.B n) (st.u (tailIdx j₀ i') n) *
                gleasonNorm (S.B n) (st.u (tailIdx j₀ j') n) /
                gleasonNorm (S.B n) (st.u (tailIdx j₀ (tailIdx j' m)) n)) := by
  have hu_lt_ρ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin d, gleasonNorm (S.B n) (st.u i n) < ρ :=
    Filter.eventually_all.mpr fun i ↦
      ((Metric.tendsto_nhds.mp (st.hu_lim i)) ρ hρ_pos).mono fun n hn ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  refine (hu_lt_ρ.and st.hraw).mono
    fun n ⟨huρ, hrawn⟩ hBinv _ hu_sub i' j' hij' b₁ b₂ ↦ ?_
  have hu_full : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ :=
    fun i ↦ Subgroup.subset_closure (huρ i)
  have hij : tailIdx j₀ i' < tailIdx j₀ j' := by
    change (tailIdx j₀ i').val < (tailIdx j₀ j').val
    simp only [val_tailIdx]
    exact Nat.add_lt_add_left hij' _
  have hmem := hrawn hBinv hu_full (tailIdx j₀ i') (tailIdx j₀ j') hij b₁ b₂
  have hrank : d - ((tailIdx j₀ j').val + 1) = (d - (j₀.val + 1)) - (j'.val + 1) := by
    simp only [val_tailIdx]; omega
  have hprog : noncommProgression
      (tailGen (fun l ↦ (QuotientGroup.mk ⟨st.u l n, hu_full l⟩ :
        gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) (tailIdx j₀ j'))
      (fun m ↦ st.cRaw * gleasonNorm (S.B n) (st.u (tailIdx j₀ i') n) *
        gleasonNorm (S.B n) (st.u (tailIdx j₀ j') n) /
        gleasonNorm (S.B n) (st.u (tailIdx (tailIdx j₀ j') m) n)) =
      noncommProgression
        (tailGen (fun l ↦ (QuotientGroup.mk ⟨st.u (tailIdx j₀ l) n, hu_sub l⟩ :
          gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j')
        (fun m ↦ st.cRaw * gleasonNorm (S.B n) (st.u (tailIdx j₀ i') n) *
          gleasonNorm (S.B n) (st.u (tailIdx j₀ j') n) /
          gleasonNorm (S.B n) (st.u (tailIdx j₀ (tailIdx j' m)) n)) :=
    noncommProgression_congr_fin hrank
      (fun l ↦ by
        simp only [tailGen_apply, tailIdx_tailIdx_eq j₀ j' l])
      (fun l ↦ by
        simp only [tailIdx_tailIdx_eq j₀ j' l])
  simpa only [hprog] using hmem

/-- **Pass 2 Inductive Tail Covering**: for every `m < d`, with `j_m = ⟨d - 1 - m, _⟩`, the open
Gleason ball `{q ∈ Q_n | ν(q) < ν(st.w j_m n)}` is covered a.e. by at most `N_m` left translates
of the tail progression `tailGen uq j_m` at scales
`C_m * ν(st.w j_m n) / ν(st.u (tailIdx j_m l))`. -/
theorem ProgressiveStage.exists_tail_cover {F : FiniteGleasonFrame S} {ρ : ℝ} {d : ℕ}
    (st : ProgressiveStage F ρ d) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ F.δ) :
    ∀ (m : ℕ) (hm : m < d),
      ∃ (N_m : ℕ) (C_m : ℝ), 1 ≤ N_m ∧ 0 < C_m ∧
        ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
            (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ),
            ∃ F_cov : Finset (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
              F_cov.card ≤ N_m ∧
              ∀ q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ,
                quotGleasonNorm (S.B n) hBinv ρ q <
                  gleasonNorm (S.B n) (st.w ⟨d - 1 - m, by omega⟩ n) →
                q ∈ (F_cov : Set _) * noncommProgression
                  (tailGen (fun i ↦ (QuotientGroup.mk ⟨st.u i n, hu_mem i⟩ :
                    gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ))
                    ⟨d - 1 - m, by omega⟩)
                  (fun l ↦ C_m * gleasonNorm (S.B n) (st.w ⟨d - 1 - m, by omega⟩ n) /
                    gleasonNorm (S.B n) (st.u (tailIdx ⟨d - 1 - m, by omega⟩ l) n)) := by
  classical
  have hu_pos_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin d, 0 < gleasonNorm (S.B n) (st.u i n) :=
    Filter.eventually_all.mpr st.hu_pos
  have hu_lt_ρ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin d, gleasonNorm (S.B n) (st.u i n) < ρ :=
    Filter.eventually_all.mpr fun i ↦
      ((Metric.tendsto_nhds.mp (st.hu_lim i)) ρ hρ_pos).mono fun n hn ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  intro m
  induction m with
  | zero =>
    intro h0d
    let j0 : Fin d := ⟨d - 1, Nat.sub_lt h0d one_pos⟩
    have hE0 : st.ePrev j0 = 1 := st.hE_last h0d
    refine ⟨1, 1, le_rfl, one_pos, (st.hmin j0).mono fun n hminn hBinv _ hu_mem ↦ ?_⟩
    refine ⟨{1}, by simp, fun q hqlt ↦ ?_⟩
    have hmem := hminn hBinv hu_mem q hqlt
    rw [hE0, pow_one] at hmem
    have hrank0 : d - (j0.val + 1) = 0 := by dsimp only [j0]; omega
    have hprog_one : noncommProgression
        (tailGen (fun i ↦ (QuotientGroup.mk ⟨st.u i n, hu_mem i⟩ :
          gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j0)
        (fun l ↦ st.cPrev j0 * quotGleasonNorm (S.B n) hBinv ρ q /
          gleasonNorm (S.B n) (st.u (tailIdx j0 l) n)) = {1} := by
      have heq := noncommProgression_congr_fin hrank0
        (u₁ := tailGen (fun i ↦ (QuotientGroup.mk ⟨st.u i n, hu_mem i⟩ :
          gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j0)
        (u₂ := Fin.elim0)
        (N₁ := fun l ↦ st.cPrev j0 * quotGleasonNorm (S.B n) hBinv ρ q /
          gleasonNorm (S.B n) (st.u (tailIdx j0 l) n))
        (N₂ := Fin.elim0)
        (fun l ↦ Fin.elim0 (l.cast hrank0))
        (fun l ↦ Fin.elim0 (l.cast hrank0))
      rw [heq, noncommProgression_zero]
    rw [hprog_one, Set.mem_singleton_iff] at hmem
    subst hmem
    refine ⟨1, by simp, 1, ?_, mul_one 1⟩
    exact one_mem_noncommProgression _ fun l ↦ Fin.elim0 (l.cast hrank0)
  | succ m ih =>
    intro hm1
    have hmd : m < d := Nat.lt_of_succ_lt hm1
    obtain ⟨N_m, C_m, hNm_ge, hCm_pos, hcov_m⟩ := ih hmd
    let j_m : Fin d := ⟨d - 1 - m, by omega⟩
    let j_m1 : Fin d := ⟨d - 1 - (m + 1), by omega⟩
    have hjm1_lt_jm : j_m1 < j_m := by
      change d - 1 - (m + 1) < d - 1 - m; omega
    let k : ℕ := d - (j_m1.val + 1)
    let u_sub : Fin k → ∀ n, seq.G n := fun l ↦ st.u (tailIdx j_m1 l)
    let X_sub : Fin k → LieSpace M.D := fun l ↦ st.X (tailIdx j_m1 l)
    have hli_sub : LinearIndependent ℝ X_sub :=
      st.hli.comp (tailIdx j_m1) (tailIdx_injective j_m1)
    obtain ⟨M_div, C_step, hM_div, hC_step, hred_p1⟩ :=
      F.exists_small_word_p_one hli_sub
        (fun l ↦ st.hu_pos (tailIdx j_m1 l))
        (fun l ↦ st.hu_lim (tailIdx j_m1 l))
        (fun l ↦ st.hu_X (tailIdx j_m1 l))
    let hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j_m, Finset.mem_univ _⟩
    let Mmax : ℕ := Finset.univ.sup' hne_d st.mPow
    have hMmax_ge : 1 ≤ Mmax :=
      (st.hM_pow j_m).trans (Finset.le_sup' st.mPow (Finset.mem_univ j_m))
    let C_ord : ℝ := (Mmax : ℝ)
    have hC_ord_ge : 1 ≤ C_ord := by dsimp only [C_ord]; exact_mod_cast hMmax_ge
    have hord_sub : ∀ l : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
        gleasonNorm (S.B n) (u_sub l n) ≤ C_ord * gleasonNorm (S.B n) (st.w j_m n) := by
      intro l
      have hidx_ge : j_m ≤ tailIdx j_m1 l := by
        change j_m.val ≤ (tailIdx j_m1 l).val
        simp only [val_tailIdx, j_m, j_m1]; omega
      have hw_le : ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (st.w (tailIdx j_m1 l) n) ≤ gleasonNorm (S.B n) (st.w j_m n) := by
        rcases eq_or_lt_of_le hidx_ge with heq | hlt
        · rw [← heq]; exact Filter.Eventually.of_forall fun _ ↦ le_rfl
        · exact st.hmono_w j_m (tailIdx j_m1 l) hlt
      refine hw_le.mono fun n hle ↦ ?_
      change gleasonNorm (S.B n) (st.u (tailIdx j_m1 l) n) ≤ _
      rw [st.hu_eq_pow (tailIdx j_m1 l) n]
      have hpow := gleasonNorm_pow_le (S.B n) (st.w (tailIdx j_m1 l) n) (st.mPow (tailIdx j_m1 l))
      have hMi : (st.mPow (tailIdx j_m1 l) : ℝ) ≤ C_ord := by
        dsimp only [C_ord]
        exact_mod_cast Finset.le_sup' st.mPow (Finset.mem_univ (tailIdx j_m1 l))
      calc gleasonNorm (S.B n) (st.w (tailIdx j_m1 l) n ^ st.mPow (tailIdx j_m1 l))
          ≤ (st.mPow (tailIdx j_m1 l) : ℝ) *
              gleasonNorm (S.B n) (st.w (tailIdx j_m1 l) n) := hpow
        _ ≤ C_ord * gleasonNorm (S.B n) (st.w j_m n) :=
            mul_le_mul hMi hle (gleasonNorm_nonneg _ _) (by linarith)
    let R_mult : ℝ := (M_div : ℝ) * C_ord
    have hR_pos : 0 < R_mult := by
      have hMpos : (0 : ℝ) < (M_div : ℝ) := by exact_mod_cast hM_div
      positivity
    -- Claim: a.e., every q with ν(q) < ν(w j_{m+1}) reduces in RedSet below R_mult * ν(w j_m)
    have hred_small : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
          quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) (st.w j_m1 n) →
          ∃ y ∈ RedSet hBinv ρ (fun l ↦ u_sub l n)
              (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step q,
            quotGleasonNorm (S.B n) hBinv ρ y < R_mult * gleasonNorm (S.B n) (st.w j_m n) := by
      by_contra hnot
      have hbad : ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
            (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
            (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
            quotGleasonNorm (S.B n) hBinv ρ q < gleasonNorm (S.B n) (st.w j_m1 n) ∧
            ∀ y ∈ RedSet hBinv ρ (fun l ↦ u_sub l n)
                (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step q,
              R_mult * gleasonNorm (S.B n) (st.w j_m n) ≤ quotGleasonNorm (S.B n) hBinv ρ y :=
        (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ by push Not at hn; exact hn
      have hw1_lt_ρ : ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (st.w j_m1 n) < ρ :=
        ((Metric.tendsto_nhds.mp (st.hw_lim j_m1)) ρ hρ_pos).mono fun n hn ↦ by
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
      -- Choose minimal-norm element y_n ∈ RedSet ... q_n and lift to v n : seq.G n
      have hex_v : ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∃ g : seq.G n,
            R_mult * gleasonNorm (S.B n) (st.w j_m n) ≤ gleasonNorm (S.B n) g ∧
            gleasonNorm (S.B n) g < gleasonNorm (S.B n) (st.w j_m1 n) ∧
            ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
              (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
              (hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ)
              (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
              QuotientGroup.mk ⟨g, hg_mem⟩ ∈
                RedSet hBinv ρ (fun l ↦ u_sub l n)
                  (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step q ∧
              (∀ y' ∈ RedSet hBinv ρ (fun l ↦ u_sub l n)
                  (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step q,
                gleasonNorm (S.B n) g ≤ quotGleasonNorm (S.B n) hBinv ρ y') := by
        refine (S.B_props.and (F.escape_sum.and (hw1_lt_ρ.and hbad))).mono
          fun n ⟨⟨hBfin, _, _⟩, hδn, hw1ρ,
            ⟨hBinv, hinst, hu_mem, q, hqlt, hqall⟩⟩ ↦ ?_
        let _ := hinst
        have hqρ : quotGleasonNorm (S.B n) hBinv ρ q < ρ := lt_trans hqlt hw1ρ
        have hRfin := finite_redSet hBfin hBinv hρ_le hδn (fun l ↦ u_sub l n)
          (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step hqρ
        have hq_in : q ∈ hRfin.toFinset :=
          hRfin.mem_toFinset.mpr (self_mem_redSet hBinv ρ _ _ C_step q)
        obtain ⟨ymin, hymin_mem, hymin_le⟩ :=
          Finset.exists_min_image hRfin.toFinset (quotGleasonNorm (S.B n) hBinv ρ) ⟨q, hq_in⟩
        have hymin_red := hRfin.mem_toFinset.mp hymin_mem
        obtain ⟨g_sub, hg_eq⟩ := QuotientGroup.mk_surjective ymin
        have hgnorm : gleasonNorm (S.B n) g_sub.val = quotGleasonNorm (S.B n) hBinv ρ ymin := by
          rw [← hg_eq, quotGleasonNorm_mk]
        refine ⟨g_sub.val, hgnorm.symm ▸ hqall ymin hymin_red,
          hgnorm.symm ▸ lt_of_le_of_lt hymin_red.1 hqlt,
          hBinv, hinst, hu_mem, g_sub.property, q, hg_eq.symm ▸ hymin_red, fun y' hy' ↦ ?_⟩
        rw [hgnorm]
        exact hymin_le y' (hRfin.mem_toFinset.mpr hy')
      let v : ∀ n, seq.G n := fun n ↦
        if h : ∃ g : seq.G n,
            R_mult * gleasonNorm (S.B n) (st.w j_m n) ≤ gleasonNorm (S.B n) g ∧
            gleasonNorm (S.B n) g < gleasonNorm (S.B n) (st.w j_m1 n) ∧
            ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
              (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
              (hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ)
              (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
              QuotientGroup.mk ⟨g, hg_mem⟩ ∈
                RedSet hBinv ρ (fun l ↦ u_sub l n)
                  (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step q ∧
              (∀ y' ∈ RedSet hBinv ρ (fun l ↦ u_sub l n)
                  (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step q,
                gleasonNorm (S.B n) g ≤ quotGleasonNorm (S.B n) hBinv ρ y')
        then h.choose else 1
      have hv_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
          R_mult * gleasonNorm (S.B n) (st.w j_m n) ≤ gleasonNorm (S.B n) (v n) ∧
          gleasonNorm (S.B n) (v n) < gleasonNorm (S.B n) (st.w j_m1 n) ∧
          ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
            (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
            (hg_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ)
            (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
            QuotientGroup.mk ⟨v n, hg_mem⟩ ∈
              RedSet hBinv ρ (fun l ↦ u_sub l n) (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step q ∧
            (∀ y' ∈ RedSet hBinv ρ (fun l ↦ u_sub l n)
                (fun l ↦ hu_mem (tailIdx j_m1 l)) C_step q,
              gleasonNorm (S.B n) (v n) ≤ quotGleasonNorm (S.B n) hBinv ρ y') :=
        hex_v.mono fun n hn ↦ by
          simpa only [v, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec
      have hv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (v n) :=
        (hv_ev.and (st.hw_pos j_m)).mono fun _ ⟨⟨hge, _, _⟩, hwm⟩ ↦
          lt_of_lt_of_le (mul_pos hR_pos hwm) hge
      have hv_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (v n))
          (ultraFilter : Filter ℕ) (𝓝 0) := by
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        have hw1_sm := (Metric.tendsto_nhds.mp (st.hw_lim j_m1)) ε hε
        refine (hv_ev.and hw1_sm).mono fun n ⟨⟨_, hlt, _⟩, hwn⟩ ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hwn ⊢
        exact lt_trans hlt hwn
      obtain ⟨Y_v, -, -, hv_Y⟩ :=
        F.exists_oneParam_of_gleasonNorm_tendsto_zero hv_pos hv_lim
      have hv_pow_mem : ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
            (hu_sub : ∀ l : Fin k, u_sub l n ∈ gleasonBallSubgroup (S.B n) ρ)
            (hv_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ),
            (QuotientGroup.mk ⟨v n, hv_mem⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸
                gleasonCoreIn (S.B n) hBinv ρ) ^ st.ePrev j_m1 ∈
              noncommProgression
                (fun l ↦ (QuotientGroup.mk ⟨u_sub l n, hu_sub l⟩ :
                  gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ))
                (fun l ↦ st.cPrev j_m1 * gleasonNorm (S.B n) (v n) /
                  gleasonNorm (S.B n) (u_sub l n)) := by
        refine (hv_ev.and (st.hmin j_m1)).mono
          fun n ⟨⟨_, hlt, hBinv, hinst, hu_mem, hv_mem, _, _, _⟩, hminn⟩ ↦ ?_
        let _ := hinst
        have hqv_lt : quotGleasonNorm (S.B n) hBinv ρ
            (QuotientGroup.mk ⟨v n, hv_mem⟩) < gleasonNorm (S.B n) (st.w j_m1 n) := by
          rwa [quotGleasonNorm_mk]
        have hm := hminn hBinv hu_mem _ hqv_lt
        rw [quotGleasonNorm_mk] at hm
        exact ⟨hBinv, hinst, fun l ↦ hu_mem (tailIdx j_m1 l), hv_mem, hm⟩
      have hYv_span : Y_v ∈ Submodule.span ℝ (Set.range X_sub) :=
        F.mem_span_of_pow_mem_noncommProgression_of_raw_upperTriangular
          (fun l ↦ st.hu_pos (tailIdx j_m1 l))
          (fun l ↦ st.hu_lim (tailIdx j_m1 l))
          (fun l ↦ st.hu_X (tailIdx j_m1 l))
          hv_pos hv_lim hv_Y st.hC_raw (st.hC_prev j_m1) (st.hE_prev j_m1)
          (st.tail_raw hρ_pos j_m1) hv_pow_mem
      have hu_small : ∀ l : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (u_sub l n) ≤
            (1 / (M_div : ℝ)) * gleasonNorm (S.B n) (v n) := fun l ↦
        ((hord_sub l).and hv_ev).mono fun n ⟨h1, ⟨h2, _, _⟩⟩ ↦ by
          have hMpos : (0 : ℝ) < (M_div : ℝ) := by exact_mod_cast hM_div
          have h3 : (M_div : ℝ) * gleasonNorm (S.B n) (u_sub l n) ≤
              gleasonNorm (S.B n) (v n) := by
            have := mul_le_mul_of_nonneg_left h1 (le_of_lt hMpos)
            dsimp only [R_mult] at h2
            linarith
          have h4 := (le_div_iff₀' hMpos).mpr h3
          simpa [one_div, div_eq_inv_mul] using h4
      obtain ⟨q_fn, hq_bd, hy'_lt⟩ := hred_p1 v Y_v hv_pos hv_lim hv_Y hYv_span hu_small
      have hq_bd_all := Filter.eventually_all.mpr hq_bd
      have hfalse : ∀ᶠ n in (ultraFilter : Filter ℕ), False := by
        refine (hu_pos_all.and (hv_pos.and (hv_ev.and (hq_bd_all.and hy'_lt)))).mono
          fun n ⟨huposn, hvposn, ⟨_, _, hBinv, hinst, hu_mem, hv_mem, q, hy_red, hy_min⟩,
            hqbdn, hy'ltn⟩ ↦ ?_
        let _ := hinst
        let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
        let hu_sub : ∀ l : Fin k, u_sub l n ∈ gleasonBallSubgroup (S.B n) ρ :=
          fun l ↦ hu_mem (tailIdx j_m1 l)
        let uq : Fin k → Q := fun l ↦ QuotientGroup.mk ⟨u_sub l n, hu_sub l⟩
        let y : Q := QuotientGroup.mk ⟨v n, hv_mem⟩
        let z : Q := evalOrderedBox uq (fun l ↦ -q_fn l n)
        have hsub_y' : (⟨v n, hv_mem⟩ : gleasonBallSubgroup (S.B n) ρ) *
            evalOrderedBox (fun l ↦ (⟨u_sub l n, hu_sub l⟩ : gleasonBallSubgroup (S.B n) ρ))
              (fun l ↦ -q_fn l n) =
            ⟨v n * (List.ofFn fun l ↦ u_sub l n ^ (-q_fn l n)).prod,
              Subgroup.mul_mem _ hv_mem
                (Subgroup.list_prod_mem _ fun x hx ↦ by
                  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
                  exact Subgroup.zpow_mem _ (hu_sub l) _)⟩ := by
          apply Subtype.ext
          rw [Subgroup.coe_mul]
          congr 1
          exact map_evalOrderedBox (gleasonBallSubgroup (S.B n) ρ).subtype _ _
        have hy'_norm : quotGleasonNorm (S.B n) hBinv ρ (y * z) =
            gleasonNorm (S.B n) (v n * (List.ofFn fun l ↦ u_sub l n ^ (-q_fn l n)).prod) := by
          have hy'_mk : y * z = QuotientGroup.mk
              ((⟨v n, hv_mem⟩ : gleasonBallSubgroup (S.B n) ρ) *
                evalOrderedBox
                  (fun l ↦ (⟨u_sub l n, hu_sub l⟩ : gleasonBallSubgroup (S.B n) ρ))
                  (fun l ↦ -q_fn l n)) := by
            let π := QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ)
            change π ⟨v n, hv_mem⟩ *
                evalOrderedBox (π ∘ fun l ↦ ⟨u_sub l n, hu_sub l⟩)
                (fun l ↦ -q_fn l n) = π _
            rw [map_mul, map_evalOrderedBox]
          rw [hy'_mk, hsub_y', quotGleasonNorm_mk]
        have hy'_half : quotGleasonNorm (S.B n) hBinv ρ (y * z) <
            (1 / 2) * quotGleasonNorm (S.B n) hBinv ρ y := by
          rw [hy'_norm, quotGleasonNorm_mk]; exact hy'ltn
        have hqbd' : ∀ l : Fin k, |(q_fn l n : ℝ)| * gleasonNorm (S.B n) (u_sub l n) ≤
            C_step * quotGleasonNorm (S.B n) hBinv ρ y := fun l ↦ by
          rw [quotGleasonNorm_mk]; exact hqbdn l
        have hy'_red : y * z ∈ RedSet hBinv ρ (fun l ↦ u_sub l n) hu_sub C_step q :=
          halving_mem_redSet hBinv ρ (fun l ↦ huposn (tailIdx j_m1 l)) hC_step hy_red
            (fun l ↦ q_fn l n) hqbd' hy'_half
        have hle := hy_min (y * z) hy'_red
        rw [hy'_norm] at hle
        linarith
      exact (Ultrafilter.neBot _).ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
    -- Cover {y | ν(y) < R_mult * ν(w j_m)} by ≤ M_pig balls of radius ν(w j_m) and apply IH
    obtain ⟨M_pig, hM_pig, hsep⟩ :=
      F.exists_separated_card_bound (st.hw_pos j_m) (st.hw_lim j_m) hR_pos one_pos
    have hRwm_lt_ρ : ∀ᶠ n in (ultraFilter : Filter ℕ),
        R_mult * gleasonNorm (S.B n) (st.w j_m n) ≤ ρ :=
      ((Metric.tendsto_nhds.mp (st.hw_lim j_m)) (ρ / R_mult) (div_pos hρ_pos hR_pos)).mono
        fun n hn ↦ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
          exact le_of_lt ((lt_div_iff₀' hR_pos).mp hn)
    refine ⟨M_pig * N_m, C_m + 2 * C_step, Nat.mul_pos hM_pig hNm_ge, by linarith, ?_⟩
    refine (S.B_props.and (F.escape_sum.and (hu_pos_all.and ((st.hw_pos j_m).and
        ((st.hmono_w j_m1 j_m hjm1_lt_jm).and (hRwm_lt_ρ.and
          (hsep.and (hred_small.and hcov_m)))))))).mono
      fun n ⟨⟨hBfin, _, _⟩, hδn, huposn, hwm_pos, hwm_le_wm1,
        hRwm_ρ, hsepn, hredn, hcovmn⟩ hBinv _ hu_mem ↦ ?_
    let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
    have hcard_n : ∀ A : Finset (seq.G n),
        (∀ a ∈ A, gleasonNorm (S.B n) a ≤ R_mult * gleasonNorm (S.B n) (st.w j_m n)) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
          gleasonNorm (S.B n) (st.w j_m n) ≤ gleasonNorm (S.B n) (a⁻¹ * b)) →
        A.card ≤ M_pig := fun A hA1 hA2 ↦
      hsepn A hA1 (fun a ha b hb hab ↦ by simpa only [one_mul] using hA2 a ha b hb hab)
    obtain ⟨F_sep, hFsep_card, hFsep_cov⟩ :=
      exists_maximal_separated_cover hBfin hBinv hρ_le hδn hwm_pos hRwm_ρ hcard_n
    obtain ⟨F_m, hFm_card, hFm_cov⟩ := hcovmn hBinv hu_mem
    let F_cov : Finset Q := (F_sep ×ˢ F_m).image (fun p ↦ p.1 * p.2)
    refine ⟨F_cov, ?_, fun q hqlt ↦ ?_⟩
    · calc F_cov.card ≤ (F_sep ×ˢ F_m).card := Finset.card_image_le
        _ = F_sep.card * F_m.card := Finset.card_product F_sep F_m
        _ ≤ M_pig * N_m := Nat.mul_le_mul hFsep_card hFm_card
    · obtain ⟨y, hy_red, hy_lt⟩ := hredn hBinv hu_mem q hqlt
      obtain ⟨f, hfF, hfy_lt⟩ := hFsep_cov y hy_lt
      obtain ⟨g, hgF, p1, hp1, hfy_eq⟩ := hFm_cov (f⁻¹ * y) hfy_lt
      let uq : Fin d → Q := fun i ↦ QuotientGroup.mk ⟨st.u i n, hu_mem i⟩
      have hp1_sub : p1 ∈ noncommProgression (tailGen uq j_m1)
          (fun l ↦ C_m * gleasonNorm (S.B n) (st.w j_m1 n) /
            gleasonNorm (S.B n) (st.u (tailIdx j_m1 l) n)) := by
        let idxMap : Fin (d - (j_m.val + 1)) → Fin (d - (j_m1.val + 1)) :=
          fun l ↦ ⟨l.val + 1, by dsimp only [j_m, j_m1]; omega⟩
        have hidx_inj : Function.Injective idxMap := fun a b hab ↦
          Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab))
        have hidx_eq : ∀ l, tailIdx j_m1 (idxMap l) = tailIdx j_m l := fun l ↦ by
          apply Fin.ext; simp only [val_tailIdx, idxMap, j_m, j_m1]; omega
        refine noncommProgression_reidx_subset idxMap hidx_inj
          (fun l ↦ by simp only [tailGen_apply, hidx_eq]; rfl)
          (fun l ↦ div_nonneg (mul_nonneg (le_of_lt hCm_pos) (gleasonNorm_nonneg _ _))
            (le_of_lt (huposn (tailIdx j_m1 l))))
          (fun l ↦ ?_) hp1
        rw [hidx_eq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwm_le_wm1 (le_of_lt hCm_pos))
          (le_of_lt (huposn (tailIdx j_m l)))
      have hyq_sub : y⁻¹ * q ∈ noncommProgression (tailGen uq j_m1)
          (fun l ↦ (2 * C_step) * gleasonNorm (S.B n) (st.w j_m1 n) /
            gleasonNorm (S.B n) (st.u (tailIdx j_m1 l) n)) := by
        refine noncommProgression_mono_scale (tailGen uq j_m1) (fun l ↦ ?_) hy_red.2
        have hdiff_le : quotGleasonNorm (S.B n) hBinv ρ q - quotGleasonNorm (S.B n) hBinv ρ y ≤
            gleasonNorm (S.B n) (st.w j_m1 n) := by
          have := quotGleasonNorm_nonneg (B := S.B n) (hBinv := hBinv) (ρ := ρ) y
          linarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff_le (by linarith))
          (le_of_lt (huposn (tailIdx j_m1 l)))
      have hprod_mem : p1 * (y⁻¹ * q) ∈ noncommProgression (tailGen uq j_m1)
          (fun l ↦ (C_m + 2 * C_step) * gleasonNorm (S.B n) (st.w j_m1 n) /
            gleasonNorm (S.B n) (st.u (tailIdx j_m1 l) n)) := by
        refine noncommProgression_mono_scale (tailGen uq j_m1) (fun l ↦ ?_)
          (mul_mem_noncommProgression_add hp1_sub hyq_sub)
        rw [← add_div, ← add_mul]
      refine ⟨f * g, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(f, g), Finset.mem_product.mpr ⟨hfF, hgF⟩, rfl⟩),
        p1 * (y⁻¹ * q), hprod_mem, ?_⟩
      have hy_eq : y = f * (g * p1) := eq_mul_of_inv_mul_eq hfy_eq.symm
      calc (f * g) * (p1 * (y⁻¹ * q)) = (f * (g * p1)) * (y⁻¹ * q) := by group
        _ = y * (y⁻¹ * q) := by rw [← hy_eq]
        _ = q := by group

/-- **Pass 2 Top-Level Covering**: for any full-rank `ProgressiveStage F ρ d`
(`d = Module.finrank ℝ (LieSpace M.D)`) and any `η > 0`, there exist `η_cov > 0` and
`N_cov ≥ 1` such that a.e. the open Gleason ball `{q ∈ Q_n | ν(q) < η_cov}` is covered by at
most `N_cov` left translates of `noncommProgression uq (fun i ↦ η / ν(st.u i n))`. -/
theorem ProgressiveStage.exists_ball_cover {F : FiniteGleasonFrame S} {ρ : ℝ}
    (st : ProgressiveStage F ρ (Module.finrank ℝ (LieSpace M.D)))
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ F.δ) {η : ℝ} (hη : 0 < η) :
    ∃ (η_cov : ℝ) (N_cov : ℕ), 0 < η_cov ∧ 1 ≤ N_cov ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin (Module.finrank ℝ (LieSpace M.D)),
            st.u i n ∈ gleasonBallSubgroup (S.B n) ρ),
          ∃ F_cov : Finset (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
            F_cov.card ≤ N_cov ∧
            ∀ q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ,
              quotGleasonNorm (S.B n) hBinv ρ q < η_cov →
              q ∈ (F_cov : Set _) * noncommProgression
                (fun i ↦ (QuotientGroup.mk ⟨st.u i n, hu_mem i⟩ :
                  gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ))
                (fun i ↦ η / gleasonNorm (S.B n) (st.u i n)) := by
  classical
  let d := Module.finrank ℝ (LieSpace M.D)
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · -- Rank 0: Lie space is trivial, so a.e. all sufficiently small elements of Q_n equal 1.
    have htriv : ∃ η_cov : ℝ, 0 < η_cov ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
          quotGleasonNorm (S.B n) hBinv ρ q < η_cov → q = 1 := by
      by_contra hnot
      push Not at hnot
      have hP : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∃ g : seq.G n, 0 < gleasonNorm (S.B n) g ∧
            gleasonNorm (S.B n) g < 1 / ((k : ℝ) + 1) := by
        intro k
        have hε : 0 < min ρ (1 / ((k : ℝ) + 1)) := lt_min hρ_pos (by positivity)
        have hbad := hnot (min ρ (1 / ((k : ℝ) + 1))) hε
        refine hbad.mono fun n hn ↦ ?_
        obtain ⟨hBinv, hinst, q, hqlt, hqne1⟩ := hn
        let _ := hinst
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rw [quotGleasonNorm_mk] at hqlt
        have hgpos : 0 < gleasonNorm (S.B n) g.val := by
          refine lt_of_le_of_ne (gleasonNorm_nonneg _ _) (Ne.symm fun hz ↦ hqne1 ?_)
          exact (quotGleasonNorm_eq_zero_iff (QuotientGroup.mk g)).mp (by rwa [quotGleasonNorm_mk])
        exact ⟨g.val, hgpos, lt_of_lt_of_le hqlt (min_le_right _ _)⟩
      obtain ⟨idx, hidx_ge, hidx_P⟩ := exists_ultraFilter_diag hP
      let v : ∀ n, seq.G n := fun n ↦
        if h : ∃ g : seq.G n, 0 < gleasonNorm (S.B n) g ∧
            gleasonNorm (S.B n) g < 1 / ((idx n : ℝ) + 1)
        then h.choose else 1
      have hv_spec : ∀ᶠ n in (ultraFilter : Filter ℕ),
          0 < gleasonNorm (S.B n) (v n) ∧
          gleasonNorm (S.B n) (v n) < 1 / ((idx n : ℝ) + 1) :=
        hidx_P.mono fun n hn ↦ by
          simpa only [v, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec
      have hv_pos := hv_spec.mono fun _ h ↦ h.1
      have hv_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (v n))
          (ultraFilter : Filter ℕ) (𝓝 0) := by
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        refine (hv_spec.and (hidx_ge k)).mono fun n ⟨⟨_, hlt⟩, hge⟩ ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)]
        have hkpos : (0 : ℝ) < (idx n : ℝ) + 1 := by positivity
        have h1 : 1 / ((idx n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hkpos]
          have hgeR : (k : ℝ) ≤ (idx n : ℝ) := by exact_mod_cast hge
          have h1ε := (div_lt_iff₀ hε).mp hk
          nlinarith
        exact lt_trans hlt h1
      obtain ⟨Y, hY_ne, _, _⟩ :=
        F.exists_oneParam_of_gleasonNorm_tendsto_zero hv_pos hv_lim
      have hsub : Subsingleton (LieSpace M.D) := Module.finrank_zero_iff.mp hd0
      exact hY_ne (Subsingleton.elim Y 0)
    obtain ⟨η_cov, hη_cov, htriv_ae⟩ := htriv
    refine ⟨η_cov, 1, hη_cov, le_rfl, htriv_ae.mono fun n hn hBinv _ hu_mem ↦ ?_⟩
    refine ⟨{1}, by simp, fun q hqlt ↦ ?_⟩
    rw [hn hBinv q hqlt]
    refine ⟨1, by simp, 1, ?_, mul_one 1⟩
    exact one_mem_noncommProgression _ fun i ↦ False.elim (by have := i.isLt; omega)
  · -- Positive rank d ≥ 1: st.X spans all of LieSpace M.D.
    have hspan_top : Submodule.span ℝ (Set.range st.X) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card st.hli, Fintype.card_fin]
    have hu_pos_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ i : Fin d, 0 < gleasonNorm (S.B n) (st.u i n) :=
      Filter.eventually_all.mpr st.hu_pos
    obtain ⟨M_div, C_step, hM_div, hC_step, hred_p1⟩ :=
      F.exists_small_word_p_one st.hli st.hu_pos st.hu_lim st.hu_X
    obtain ⟨C_ord, hC_ord_ge, hord_u⟩ := st.exists_ord_bound hd
    let R_mult : ℝ := (M_div : ℝ) * C_ord
    have hR_pos : 0 < R_mult := by
      have hMpos : (0 : ℝ) < (M_div : ℝ) := by exact_mod_cast hM_div
      positivity
    -- Step 1: ∃ η₁ > 0 below which every q reduces in RedSet below R_mult * ν(st.w 0 n).
    have hex_η1 : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ ρ ∧
        ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
          (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
          quotGleasonNorm (S.B n) hBinv ρ q < η₁ →
          ∃ y ∈ RedSet hBinv ρ (fun i ↦ st.u i n) hu_mem C_step q,
            quotGleasonNorm (S.B n) hBinv ρ y <
              R_mult * gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n) := by
      by_contra hnot
      push Not at hnot
      have hP : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∃ g : seq.G n,
            R_mult * gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n) ≤ gleasonNorm (S.B n) g ∧
            gleasonNorm (S.B n) g < 1 / ((k : ℝ) + 1) ∧
            ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
              (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
              (hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ)
              (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
              QuotientGroup.mk ⟨g, hg_mem⟩ ∈
                RedSet hBinv ρ (fun i ↦ st.u i n) hu_mem C_step q ∧
              (∀ y' ∈ RedSet hBinv ρ (fun i ↦ st.u i n) hu_mem C_step q,
                gleasonNorm (S.B n) g ≤ quotGleasonNorm (S.B n) hBinv ρ y') := by
        intro k
        let εk : ℝ := min ρ (1 / ((k : ℝ) + 1))
        have hεk_pos : 0 < εk := lt_min hρ_pos (by positivity)
        have hεk_le : εk ≤ ρ := min_le_left _ _
        have hbad := hnot εk hεk_pos hεk_le
        refine (S.B_props.and (F.escape_sum.and hbad)).mono
          fun n ⟨⟨hBfin, _, _⟩, hδn, hn⟩ ↦ ?_
        obtain ⟨hBinv, hinst, hu_mem, q, hqlt, hqall⟩ := hn
        let _ := hinst
        have hqρ : quotGleasonNorm (S.B n) hBinv ρ q < ρ := lt_of_lt_of_le hqlt hεk_le
        have hRfin := finite_redSet hBfin hBinv hρ_le hδn (fun i ↦ st.u i n) hu_mem C_step hqρ
        have hq_in : q ∈ hRfin.toFinset :=
          hRfin.mem_toFinset.mpr (self_mem_redSet hBinv ρ _ _ C_step q)
        obtain ⟨ymin, hymin_mem, hymin_le⟩ :=
          Finset.exists_min_image hRfin.toFinset (quotGleasonNorm (S.B n) hBinv ρ) ⟨q, hq_in⟩
        have hymin_red := hRfin.mem_toFinset.mp hymin_mem
        obtain ⟨g_sub, hg_eq⟩ := QuotientGroup.mk_surjective ymin
        have hgnorm : gleasonNorm (S.B n) g_sub.val = quotGleasonNorm (S.B n) hBinv ρ ymin := by
          rw [← hg_eq, quotGleasonNorm_mk]
        refine ⟨g_sub.val, hgnorm.symm ▸ hqall ymin hymin_red,
          hgnorm.symm ▸ lt_of_le_of_lt hymin_red.1 (lt_of_lt_of_le hqlt (min_le_right _ _)),
          hBinv, hinst, hu_mem, g_sub.property, q, hg_eq.symm ▸ hymin_red, fun y' hy' ↦ ?_⟩
        rw [hgnorm]
        exact hymin_le y' (hRfin.mem_toFinset.mpr hy')
      obtain ⟨idx, hidx_ge, hidx_P⟩ := exists_ultraFilter_diag hP
      let v : ∀ n, seq.G n := fun n ↦
        if h : ∃ g : seq.G n,
            R_mult * gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n) ≤ gleasonNorm (S.B n) g ∧
            gleasonNorm (S.B n) g < 1 / ((idx n : ℝ) + 1) ∧
            ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
              (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
              (hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ)
              (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
              QuotientGroup.mk ⟨g, hg_mem⟩ ∈
                RedSet hBinv ρ (fun i ↦ st.u i n) hu_mem C_step q ∧
              (∀ y' ∈ RedSet hBinv ρ (fun i ↦ st.u i n) hu_mem C_step q,
                gleasonNorm (S.B n) g ≤ quotGleasonNorm (S.B n) hBinv ρ y')
        then h.choose else 1
      have hv_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
          R_mult * gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n) ≤ gleasonNorm (S.B n) (v n) ∧
          gleasonNorm (S.B n) (v n) < 1 / ((idx n : ℝ) + 1) ∧
          ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
            (hu_mem : ∀ i : Fin d, st.u i n ∈ gleasonBallSubgroup (S.B n) ρ)
            (hg_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ)
            (q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
            QuotientGroup.mk ⟨v n, hg_mem⟩ ∈
              RedSet hBinv ρ (fun i ↦ st.u i n) hu_mem C_step q ∧
            (∀ y' ∈ RedSet hBinv ρ (fun i ↦ st.u i n) hu_mem C_step q,
              gleasonNorm (S.B n) (v n) ≤ quotGleasonNorm (S.B n) hBinv ρ y') :=
        hidx_P.mono fun n hn ↦ by
          simpa only [v, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec
      have hv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (v n) :=
        (hv_ev.and (st.hw_pos ⟨0, hd⟩)).mono fun _ ⟨⟨hge, _, _⟩, hw0⟩ ↦
          lt_of_lt_of_le (mul_pos hR_pos hw0) hge
      have hv_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (v n))
          (ultraFilter : Filter ℕ) (𝓝 0) := by
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        refine (hv_ev.and (hidx_ge k)).mono fun n ⟨⟨_, hlt, _⟩, hge⟩ ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)]
        have hkpos : (0 : ℝ) < (idx n : ℝ) + 1 := by positivity
        have h1 : 1 / ((idx n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hkpos]
          have hgeR : (k : ℝ) ≤ (idx n : ℝ) := by exact_mod_cast hge
          have h1ε := (div_lt_iff₀ hε).mp hk
          nlinarith
        exact lt_trans hlt h1
      obtain ⟨Y_v, -, -, hv_Y⟩ :=
        F.exists_oneParam_of_gleasonNorm_tendsto_zero hv_pos hv_lim
      have hYv_span : Y_v ∈ Submodule.span ℝ (Set.range st.X) := by
        rw [hspan_top]; trivial
      have hu_small : ∀ i : Fin d, ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (st.u i n) ≤
            (1 / (M_div : ℝ)) * gleasonNorm (S.B n) (v n) := fun i ↦
        ((hord_u i).and hv_ev).mono fun n ⟨h1, ⟨h2, _, _⟩⟩ ↦ by
          have hMpos : (0 : ℝ) < (M_div : ℝ) := by exact_mod_cast hM_div
          have h3 : (M_div : ℝ) * gleasonNorm (S.B n) (st.u i n) ≤
              gleasonNorm (S.B n) (v n) := by
            have := mul_le_mul_of_nonneg_left h1 (le_of_lt hMpos)
            dsimp only [R_mult] at h2
            linarith
          have h4 := (le_div_iff₀' hMpos).mpr h3
          simpa [one_div, div_eq_inv_mul] using h4
      obtain ⟨q_fn, hq_bd, hy'_lt⟩ := hred_p1 v Y_v hv_pos hv_lim hv_Y hYv_span hu_small
      have hq_bd_all := Filter.eventually_all.mpr hq_bd
      have hfalse : ∀ᶠ n in (ultraFilter : Filter ℕ), False := by
        refine (hu_pos_all.and (hv_pos.and (hv_ev.and (hq_bd_all.and hy'_lt)))).mono
          fun n ⟨huposn, hvposn, ⟨_, _, hBinv, hinst, hu_mem, hv_mem, q, hy_red, hy_min⟩,
            hqbdn, hy'ltn⟩ ↦ ?_
        let _ := hinst
        let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
        let uq : Fin d → Q := fun i ↦ QuotientGroup.mk ⟨st.u i n, hu_mem i⟩
        let y : Q := QuotientGroup.mk ⟨v n, hv_mem⟩
        let z : Q := evalOrderedBox uq (fun i ↦ -q_fn i n)
        have hsub_y' : (⟨v n, hv_mem⟩ : gleasonBallSubgroup (S.B n) ρ) *
            evalOrderedBox (fun i ↦ (⟨st.u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
              (fun i ↦ -q_fn i n) =
            ⟨v n * (List.ofFn fun i ↦ st.u i n ^ (-q_fn i n)).prod,
              Subgroup.mul_mem _ hv_mem
                (Subgroup.list_prod_mem _ fun x hx ↦ by
                  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
                  exact Subgroup.zpow_mem _ (hu_mem i) _)⟩ := by
          apply Subtype.ext
          rw [Subgroup.coe_mul]
          congr 1
          exact map_evalOrderedBox (gleasonBallSubgroup (S.B n) ρ).subtype _ _
        have hy'_norm : quotGleasonNorm (S.B n) hBinv ρ (y * z) =
            gleasonNorm (S.B n) (v n * (List.ofFn fun i ↦ st.u i n ^ (-q_fn i n)).prod) := by
          have hy'_mk : y * z = QuotientGroup.mk
              ((⟨v n, hv_mem⟩ : gleasonBallSubgroup (S.B n) ρ) *
                evalOrderedBox
                  (fun i ↦ (⟨st.u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
                  (fun i ↦ -q_fn i n)) := by
            let π := QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ)
            change π ⟨v n, hv_mem⟩ *
                evalOrderedBox (π ∘ fun i ↦ ⟨st.u i n, hu_mem i⟩)
                (fun i ↦ -q_fn i n) = π _
            rw [map_mul, map_evalOrderedBox]
          rw [hy'_mk, hsub_y', quotGleasonNorm_mk]
        have hy'_half : quotGleasonNorm (S.B n) hBinv ρ (y * z) <
            (1 / 2) * quotGleasonNorm (S.B n) hBinv ρ y := by
          rw [hy'_norm, quotGleasonNorm_mk]; exact hy'ltn
        have hqbd' : ∀ i : Fin d, |(q_fn i n : ℝ)| * gleasonNorm (S.B n) (st.u i n) ≤
            C_step * quotGleasonNorm (S.B n) hBinv ρ y := fun i ↦ by
          rw [quotGleasonNorm_mk]; exact hqbdn i
        have hy'_red : y * z ∈ RedSet hBinv ρ (fun i ↦ st.u i n) hu_mem C_step q :=
          halving_mem_redSet hBinv ρ huposn hC_step hy_red (fun i ↦ q_fn i n) hqbd' hy'_half
        have hle := hy_min (y * z) hy'_red
        rw [hy'_norm] at hle
        linarith
      exact (Ultrafilter.neBot _).ne (Filter.eventually_false_iff_eq_bot.mp hfalse)
    obtain ⟨η₁, hη₁_pos, -, hred_η1⟩ := hex_η1
    -- Step 2: combine maximal separated cover below R_mult * ν(st.w 0) with tail cover at d - 1.
    obtain ⟨N_bot, C_bot, hNbot_ge, hCbot_pos, hcov_bot⟩ :=
      st.exists_tail_cover hρ_pos hρ_le (d - 1) (Nat.sub_lt hd one_pos)
    obtain ⟨M_pig, hM_pig, hsep⟩ :=
      F.exists_separated_card_bound (st.hw_pos ⟨0, hd⟩) (st.hw_lim ⟨0, hd⟩) hR_pos one_pos
    let η_cov : ℝ := min η₁ (η / (4 * C_step))
    have hη_cov_pos : 0 < η_cov := lt_min hη₁_pos (by positivity)
    have hRwm_lt_ρ : ∀ᶠ n in (ultraFilter : Filter ℕ),
        R_mult * gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n) ≤ ρ :=
      ((Metric.tendsto_nhds.mp (st.hw_lim ⟨0, hd⟩)) (ρ / R_mult) (div_pos hρ_pos hR_pos)).mono
        fun n hn ↦ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
          exact le_of_lt ((lt_div_iff₀' hR_pos).mp hn)
    have hCbot_le : ∀ᶠ n in (ultraFilter : Filter ℕ),
        C_bot * gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n) ≤ η / 2 :=
      ((Metric.tendsto_nhds.mp (st.hw_lim ⟨0, hd⟩)) ((η / 2) / C_bot)
        (div_pos (by linarith) hCbot_pos)).mono fun n hn ↦ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
          exact le_of_lt ((lt_div_iff₀' hCbot_pos).mp hn)
    refine ⟨η_cov, M_pig * N_bot, hη_cov_pos, Nat.mul_pos hM_pig hNbot_ge, ?_⟩
    refine (S.B_props.and (F.escape_sum.and (hu_pos_all.and ((st.hw_pos ⟨0, hd⟩).and
        (hRwm_lt_ρ.and (hCbot_le.and (hsep.and (hred_η1.and hcov_bot)))))))).mono
      fun n ⟨⟨hBfin, _, _⟩, hδn, huposn, hw0_pos, hRwm_ρ, hCbotn, hsepn, hredn, hcovbotn⟩
        hBinv _ hu_mem ↦ ?_
    let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
    have hcard_n : ∀ A : Finset (seq.G n),
        (∀ a ∈ A, gleasonNorm (S.B n) a ≤
          R_mult * gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n)) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
          gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n) ≤ gleasonNorm (S.B n) (a⁻¹ * b)) →
        A.card ≤ M_pig := fun A hA1 hA2 ↦
      hsepn A hA1 (fun a ha b hb hab ↦ by simpa only [one_mul] using hA2 a ha b hb hab)
    obtain ⟨F_sep, hFsep_card, hFsep_cov⟩ :=
      exists_maximal_separated_cover hBfin hBinv hρ_le hδn hw0_pos hRwm_ρ hcard_n
    obtain ⟨F_bot, hFbot_card, hFbot_cov⟩ := hcovbotn hBinv hu_mem
    have hidx0 : (⟨d - 1 - (d - 1), by omega⟩ : Fin d) = ⟨0, hd⟩ := by
      apply Fin.ext; simp only [Nat.sub_self]
    let F_cov : Finset Q := (F_sep ×ˢ F_bot).image (fun p ↦ p.1 * p.2)
    refine ⟨F_cov, ?_, fun q hqlt ↦ ?_⟩
    · calc F_cov.card ≤ (F_sep ×ˢ F_bot).card := Finset.card_image_le
        _ = F_sep.card * F_bot.card := Finset.card_product F_sep F_bot
        _ ≤ M_pig * N_bot := Nat.mul_le_mul hFsep_card hFbot_card
    · have hqlt1 : quotGleasonNorm (S.B n) hBinv ρ q < η₁ :=
        lt_of_lt_of_le hqlt (min_le_left _ _)
      obtain ⟨y, hy_red, hy_lt⟩ := hredn hBinv hu_mem q hqlt1
      obtain ⟨f, hfF, hfy_lt⟩ := hFsep_cov y hy_lt
      have hfy_lt' : quotGleasonNorm (S.B n) hBinv ρ (f⁻¹ * y) <
          gleasonNorm (S.B n) (st.w ⟨d - 1 - (d - 1), by omega⟩ n) := by
        rwa [hidx0]
      obtain ⟨g, hgF, p1, hp1, hfy_eq⟩ := hFbot_cov (f⁻¹ * y) hfy_lt'
      let uq : Fin d → Q := fun i ↦ QuotientGroup.mk ⟨st.u i n, hu_mem i⟩
      have hp1_full : p1 ∈ noncommProgression uq
          (fun i ↦ (η / 2) / gleasonNorm (S.B n) (st.u i n)) := by
        refine noncommProgression_tailGen_subset uq ⟨d - 1 - (d - 1), by omega⟩
          (fun i ↦ div_nonneg (by linarith) (le_of_lt (huposn i)))
          (fun l ↦ ?_) hp1
        have hw_eq : gleasonNorm (S.B n) (st.w ⟨d - 1 - (d - 1), by omega⟩ n) =
            gleasonNorm (S.B n) (st.w ⟨0, hd⟩ n) := by rw [hidx0]
        rw [hw_eq]
        exact div_le_div_of_nonneg_right hCbotn (le_of_lt (huposn _))
      have hyq_full : y⁻¹ * q ∈ noncommProgression uq
          (fun i ↦ (η / 2) / gleasonNorm (S.B n) (st.u i n)) := by
        refine noncommProgression_mono_scale uq (fun i ↦ ?_) hy_red.2
        have hnum : 2 * C_step * (quotGleasonNorm (S.B n) hBinv ρ q -
            quotGleasonNorm (S.B n) hBinv ρ y) ≤ η / 2 := by
          have hy_nn := quotGleasonNorm_nonneg (B := S.B n) (hBinv := hBinv) (ρ := ρ) y
          have hq_le : quotGleasonNorm (S.B n) hBinv ρ q ≤ η / (4 * C_step) :=
            le_of_lt (lt_of_lt_of_le hqlt (min_le_right _ _))
          have h1 : 2 * C_step * (η / (4 * C_step)) = η / 2 := by
            field_simp [ne_of_gt hC_step]; ring
          nlinarith
        exact div_le_div_of_nonneg_right hnum (le_of_lt (huposn i))
      have hprod_mem : p1 * (y⁻¹ * q) ∈ noncommProgression uq
          (fun i ↦ η / gleasonNorm (S.B n) (st.u i n)) := by
        refine noncommProgression_mono_scale uq (fun i ↦ ?_)
          (mul_mem_noncommProgression_add hp1_full hyq_full)
        rw [← add_div, add_halves]
      refine ⟨f * g, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(f, g), Finset.mem_product.mpr ⟨hfF, hgF⟩, rfl⟩),
        p1 * (y⁻¹ * q), hprod_mem, ?_⟩
      have hy_eq : y = f * (g * p1) := eq_mul_of_inv_mul_eq hfy_eq.symm
      calc (f * g) * (p1 * (y⁻¹ * q)) = (f * (g * p1)) * (y⁻¹ * q) := by group
        _ = y * (y⁻¹ * q) := by rw [← hy_eq]
        _ = q := by group

/-- **Complete Progressive Basis + Covering + Box Injectivity Theorem**: inside any step-`s`
nilpotent Gleason ball quotient `Q_n` (`0 < ρ ≤ F.δ`), there exists a rank-`r`
(`r = Module.finrank ℝ (LieSpace M.D)`) basis `u` of infinitesimal positive-norm generators that
is simultaneously raw upper-triangular, injective on `orderedBox r (η / ν(u i n)) 2` for all
`0 < η ≤ η₀`, and covers a uniform open Gleason ball `{ν < η_cov}` by `≤ N_cov` translates
for every `η > 0`. -/
theorem FiniteGleasonFrame.exists_progressive_basis_cover (F : FiniteGleasonFrame S) {ρ : ℝ}
    {s : ℕ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ F.δ)
    (hnilQ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal],
        IsNilpotentOfStep (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) s) :
    ∃ (r : ℕ) (u : Fin r → ∀ n, seq.G n) (C_raw η₀ : ℝ),
      0 ≤ C_raw ∧ 0 < η₀ ∧
      (∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n)) ∧
      (∀ i, Tendsto (fun n ↦ gleasonNorm (S.B n) (u i n))
        (ultraFilter : Filter ℕ) (𝓝 0)) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin r, u i n ∈ gleasonBallSubgroup (S.B n) ρ),
          ∀ i j : Fin r, i < j → ∀ b₁ b₂ : Bool,
            ⁅signedGen (QuotientGroup.mk ⟨u i n, hu_mem i⟩ :
                gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₁,
              signedGen (QuotientGroup.mk ⟨u j n, hu_mem j⟩ :
                gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₂⁆ ∈
              noncommProgression
                (tailGen (fun l ↦ (QuotientGroup.mk ⟨u l n, hu_mem l⟩ :
                  gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j)
                (fun m ↦ C_raw * gleasonNorm (S.B n) (u i n) * gleasonNorm (S.B n) (u j n) /
                  gleasonNorm (S.B n) (u (tailIdx j m) n))) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
          (hu_mem : ∀ i : Fin r, u i n ∈ gleasonBallSubgroup (S.B n) ρ),
          ∀ η : ℝ, 0 < η → η ≤ η₀ →
            Set.InjOn
              (evalOrderedBox (fun i ↦ (QuotientGroup.mk ⟨u i n, hu_mem i⟩ :
                gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)))
              (orderedBox r (fun i ↦ η / gleasonNorm (S.B n) (u i n)) 2)) ∧
      (∀ η : ℝ, 0 < η →
        ∃ (η_cov : ℝ) (N_cov : ℕ), 0 < η_cov ∧ 1 ≤ N_cov ∧
          ∀ᶠ n in (ultraFilter : Filter ℕ),
            ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
              (hu_mem : ∀ i : Fin r, u i n ∈ gleasonBallSubgroup (S.B n) ρ),
              ∃ F_cov : Finset
                  (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ),
                F_cov.card ≤ N_cov ∧
                ∀ q : gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ,
                  quotGleasonNorm (S.B n) hBinv ρ q < η_cov →
                  q ∈ (F_cov : Set _) * noncommProgression
                    (fun i ↦ (QuotientGroup.mk ⟨u i n, hu_mem i⟩ :
                      gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ))
                    (fun i ↦ η / gleasonNorm (S.B n) (u i n))) := by
  obtain ⟨st⟩ := F.exists_progressiveStage hρ_pos hρ_le hnilQ
  obtain ⟨η₀, hη₀_pos, hinj⟩ :=
    F.exists_eta_injOn_evalOrderedBox_of_raw_upperTriangular
      st.hli st.hu_pos st.hu_lim st.hu_X st.hC_raw st.hraw
  exact ⟨Module.finrank ℝ (LieSpace M.D), st.u, st.cRaw, η₀, st.hC_raw, hη₀_pos,
    st.hu_pos, st.hu_lim, st.hraw, hinj,
    fun η hη ↦ st.exists_ball_cover hρ_pos hρ_le hη⟩

end PassTwoCover

end Group

end
