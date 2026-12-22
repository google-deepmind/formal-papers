module

public import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Basic

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Singleton-Root Decomposition of Boxed Convolution

Auxiliary singleton-root formal power series $E_{f, g}(X) \in R\llbracket X \rrbracket$ for
$f, g \in R\llbracket X \rrbracket$ over a commutative ring $R$ and the three singleton-root
identities for scalar boxed convolution $f \boxtimes g$ over noncrossing partitions:
$f(E_{f, g}(X)) = f \boxtimes g$, $g(E_{g, f}(X)) = f \boxtimes g$, and
$E_{f, g}(X) \, E_{g, f}(X) = X (f \boxtimes g - 1)$.

## Main declarations

* `PowerSeries.boxedSingletonSeries`: singleton-root power series $E_{f, g}(X)$, with
  `PowerSeries.boxedSingletonSeries_def`, `PowerSeries.constantCoeff_boxedSingletonSeries`,
  `PowerSeries.coeff_boxedSingletonSeries_succ`,
  `PowerSeries.coeff_boxedSingletonSeries_of_ne_zero`, and
  `PowerSeries.coeff_one_boxedSingletonSeries`.
* `PowerSeries.subst_boxedSingletonSeries_left`, `PowerSeries.subst_boxedSingletonSeries_right`,
  and `PowerSeries.boxedSingletonSeries_mul_symm`: compositional and product decompositions of
  $f \boxtimes g$ for normalized formal power series ($f(0) = g(0) = 1$).
* `PowerSeries.boxedSingletonSeries_one_add_X_left`, `PowerSeries.boxedSingletonSeries_one_add_X`:
  evaluations at the boxed-convolution unit $1 + X$.
-/

public section

open Finset PowerSeries TauCeti TauCeti.NoncrossingPartition

namespace PowerSeries

section SingletonDecomposition

variable {R : Type*} [CommRing R]

/-- The auxiliary singleton-root formal power series `E_{f, g}(X) ∈ R⟦X⟧` with zero constant term
and positive-degree coefficients summing `(∏_{B ∈ π, B ≠ {0}} f_{|B|}) (∏_{C ∈ K(π)} g_{|C|})`
over noncrossing partitions `π ∈ NC(m)` in which `{0}` is a singleton block. -/
noncomputable def boxedSingletonSeries (f g : R⟦X⟧) : R⟦X⟧ :=
  mk fun m ↦ match m with
    | 0 => 0
    | n + 1 =>
      ∑ π : NoncrossingPartition (univ : Finset (Fin (n + 1))),
        if ({0} : Finset (Fin (n + 1))) ∈ π.val.parts then
          (∏ B ∈ π.val.parts.erase {0}, coeff #B f) *
            ∏ C ∈ (kreweras π).val.parts, coeff #C g
        else 0

/-- Definitional unfolding of `PowerSeries.boxedSingletonSeries`. -/
theorem boxedSingletonSeries_def (f g : R⟦X⟧) :
    boxedSingletonSeries f g = mk fun m ↦ match m with
      | 0 => 0
      | n + 1 =>
        ∑ π : NoncrossingPartition (univ : Finset (Fin (n + 1))),
          if ({0} : Finset (Fin (n + 1))) ∈ π.val.parts then
            (∏ B ∈ π.val.parts.erase {0}, coeff #B f) *
              ∏ C ∈ (kreweras π).val.parts, coeff #C g
          else 0 := (rfl)

/-- The constant coefficient of `PowerSeries.boxedSingletonSeries f g` is `0`. -/
@[simp, grind =] theorem constantCoeff_boxedSingletonSeries (f g : R⟦X⟧) :
    constantCoeff (boxedSingletonSeries f g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, boxedSingletonSeries_def, coeff_mk]

/-- Coefficient formula for `PowerSeries.boxedSingletonSeries` at positive degree `n + 1`. -/
theorem coeff_boxedSingletonSeries_succ (n : ℕ) (f g : R⟦X⟧) :
    coeff (n + 1) (boxedSingletonSeries f g) =
      ∑ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin (n + 1))))).filter
          (fun π ↦ ({0} : Finset (Fin (n + 1))) ∈ π.val.parts),
        (∏ B ∈ π.val.parts.erase {0}, coeff #B f) *
          ∏ C ∈ (kreweras π).val.parts, coeff #C g := by
  rw [boxedSingletonSeries_def, coeff_mk, sum_filter]

/-- Coefficient formula for `PowerSeries.boxedSingletonSeries` at any nonzero degree `m ≠ 0`. -/
theorem coeff_boxedSingletonSeries_of_ne_zero {m : ℕ} (hm : m ≠ 0) (f g : R⟦X⟧) :
    coeff m (boxedSingletonSeries f g) =
      ∑ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin m)))).filter
          (fun π ↦ ({⟨0, Nat.pos_of_ne_zero hm⟩} : Finset (Fin m)) ∈ π.val.parts),
        (∏ B ∈ π.val.parts.erase {⟨0, Nat.pos_of_ne_zero hm⟩}, coeff #B f) *
          ∏ C ∈ (kreweras π).val.parts, coeff #C g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact coeff_boxedSingletonSeries_succ n f g

/-- The linear coefficient of `PowerSeries.boxedSingletonSeries f g` equals `coeff 1 g`. -/
@[simp, grind =] theorem coeff_one_boxedSingletonSeries (f g : R⟦X⟧) :
    coeff 1 (boxedSingletonSeries f g) = coeff 1 g := by
  have hbt : (⊥ : NoncrossingPartition (univ : Finset (Fin 1))) = ⊤ :=
    bot_eq_top_iff_card_le_one.2 (by simp)
  rw [coeff_boxedSingletonSeries_succ 0, sum_filter,
    Fintype.sum_eq_single ⊥ fun π hπ ↦ absurd (le_bot_iff.1 (hbt ▸ le_top)) hπ,
    kreweras_bot, ← hbt]
  simp

private theorem prod_image_map_coeff {α β : Type*} [DecidableEq β] (e : α ↪ β)
    (s : Finset (Finset α)) (h : R⟦X⟧) :
    ∏ B ∈ s.image (Finset.map e), coeff #B h = ∏ B ∈ s, coeff #B h := by
  classical rw [prod_image fun _ _ _ _ h' ↦ Finset.map_injective e h']; simp_rw [card_map]

private theorem singleton_zero_mem_parts_iff_last_mem_kreweras {k : ℕ}
    (σ : NoncrossingPartition (univ : Finset (Fin (k + 1)))) :
    ({0} : Finset (Fin (k + 1))) ∈ σ.val.parts ↔ Fin.last k ∈ (kreweras σ).val.part 0 := by
  have hpart : ({0} : Finset (Fin (k + 1))) ∈ σ.val.parts ↔ σ.val.part 0 = {0} :=
    ⟨fun h ↦ σ.val.part_eq_of_mem h (mem_singleton_self 0),
     fun h ↦ h ▸ σ.val.part_mem.2 (mem_univ 0)⟩
  rw [hpart, coe_kreweras, Finpartition.mem_part_kreweras_iff]
  simp only [mem_univ, true_and, Set.uIoc_of_le (Fin.zero_le (Fin.last k)), Set.mem_Ioc,
    Fin.pos_iff_ne_zero, Fin.le_last, and_true]
  exact ⟨fun h0 x y hy hx0 hy0 ↦ hx0 <| mem_singleton.1 <| h0 ▸ (hy0 ▸ σ.val.mem_part_comm.1 hy),
    fun h ↦ Finset.ext fun x ↦ by
      rw [mem_singleton]
      exact ⟨fun hx ↦ by_contra fun hx0 ↦ h x 0 (σ.val.mem_part_comm.1 hx) hx0 rfl,
        by rintro rfl; exact σ.val.mem_part_self.2 (mem_univ 0)⟩⟩

private theorem last_mem_part_zero_iff_singleton_last_mem_kreweras {k : ℕ}
    (τ : NoncrossingPartition (univ : Finset (Fin (k + 1)))) :
    Fin.last k ∈ τ.val.part 0 ↔ ({Fin.last k} : Finset (Fin (k + 1))) ∈ (kreweras τ).val.parts := by
  have hτ : kreweras (rotate (k + 1) (kreweras τ)) = τ := by
    rw [kreweras_rotate, kreweras_kreweras, OrderIso.apply_symm_apply]
  have h1 := singleton_zero_mem_parts_iff_last_mem_kreweras (rotate (k + 1) (kreweras τ))
  rw [hτ, parts_rotate] at h1
  rw [← h1]
  have himg : ({Fin.last k} : Finset (Fin (k + 1))).map (finRotate (k + 1)).toEmbedding = {0} := by
    ext x; simp only [mem_map, mem_singleton, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨_, rfl, rfl⟩; exact finRotate_last,
      by rintro rfl; exact ⟨Fin.last k, rfl, finRotate_last⟩⟩
  rw [← himg]; refine ⟨fun h ↦ ?_, fun h ↦ mem_image_of_mem _ h⟩
  obtain ⟨B, hB, hBeq⟩ := mem_image.1 h
  exact (Finset.map_injective _ hBeq) ▸ hB

private theorem card_singleton_zero_mem_parts (k : ℕ) :
    Fintype.card {σ : NoncrossingPartition (univ : Finset (Fin (k + 1))) //
      ({0} : Finset (Fin (k + 1))) ∈ σ.val.parts} = catalan k := by
  rw [Fintype.card_congr (singletonPartEquiv (mem_univ (0 : Fin (k + 1)))),
    card_eq_catalan, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

private theorem card_last_mem_part_zero (k : ℕ) :
    Fintype.card {τ : NoncrossingPartition (univ : Finset (Fin (k + 1))) //
      Fin.last k ∈ τ.val.part 0} = catalan k := by
  let e := Equiv.ofBijective kreweras (kreweras_bijective (s := (univ : Finset (Fin (k + 1)))))
  have heq : {τ : NoncrossingPartition (univ : Finset (Fin (k + 1))) //
      Fin.last k ∈ τ.val.part 0} ≃
      {σ : NoncrossingPartition (univ : Finset (Fin (k + 1))) //
        ({0} : Finset (Fin (k + 1))) ∈ σ.val.parts} :=
    e.symm.subtypeEquiv fun τ ↦ by
      have hk : kreweras (e.symm τ) = τ := e.apply_symm_apply τ
      rw [singleton_zero_mem_parts_iff_last_mem_kreweras, hk]
  rw [Fintype.card_congr heq, card_singleton_zero_mem_parts]

private def adjoinLastKey {a : ℕ} (P : Finpartition (univ : Finset (Fin (a + 1))))
    (z : Fin (a + 2)) : Finset (Fin (a + 1)) :=
  if h : z = Fin.last (a + 1) then P.part 0 else P.part (z.castPred h)

private def adjoinLast {a : ℕ} (P : Finpartition (univ : Finset (Fin (a + 1)))) :
    Finpartition (univ : Finset (Fin (a + 2))) :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker (adjoinLastKey P))
    fun x y ↦ decEq (adjoinLastKey P x) (adjoinLastKey P y)

private theorem mem_part_adjoinLast_iff {a : ℕ} (P : Finpartition (univ : Finset (Fin (a + 1))))
    {x y : Fin (a + 2)} :
    y ∈ (adjoinLast P).part x ↔ adjoinLastKey P x = adjoinLastKey P y := by
  let : DecidableRel (Setoid.ker (adjoinLastKey P)).r :=
    fun u v ↦ decEq (adjoinLastKey P u) (adjoinLastKey P v)
  rw [adjoinLast]; exact Finpartition.mem_part_ofSetoid_iff_rel

private theorem part_zero_adjoinLast {a : ℕ} (P : Finpartition (univ : Finset (Fin (a + 1)))) :
    (adjoinLast P).part 0 = insert (Fin.last (a + 1)) ((P.part 0).map Fin.castSuccEmb) := by
  ext z; rw [mem_part_adjoinLast_iff, mem_insert, mem_map]
  have h0 : adjoinLastKey P 0 = P.part 0 := by simp [adjoinLastKey]
  rw [h0]; by_cases hz : z = Fin.last (a + 1)
  · subst hz; simp [adjoinLastKey]
  · obtain ⟨x, rfl⟩ := Fin.eq_castSucc_of_ne_last hz
    simp only [adjoinLastKey, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc,
      Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right, false_or]
    exact ⟨fun h ↦ (P.mem_part_iff_part_eq_part (mem_univ x) (mem_univ 0)).2 h.symm,
      fun h ↦ ((P.mem_part_iff_part_eq_part (mem_univ x) (mem_univ 0)).1 h).symm⟩

private theorem part_adjoinLast_castSucc {a : ℕ} {P : Finpartition (univ : Finset (Fin (a + 1)))}
    {x : Fin (a + 1)} (hx0 : P.part x ≠ P.part 0) :
    (adjoinLast P).part x.castSucc = (P.part x).map Fin.castSuccEmb := by
  ext w; rw [mem_part_adjoinLast_iff, mem_map]
  simp only [adjoinLastKey, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]
  by_cases hw : w = Fin.last (a + 1)
  · subst hw; simp [hx0, Fin.castSucc_ne_last]
  · obtain ⟨y, rfl⟩ := Fin.eq_castSucc_of_ne_last hw
    simp only [Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc,
      Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
    exact ⟨fun h ↦ (P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).2 h.symm,
      fun h ↦ ((P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).1 h).symm⟩

private theorem parts_adjoinLast_erase {a : ℕ} (P : Finpartition (univ : Finset (Fin (a + 1)))) :
    (adjoinLast P).parts.erase ((adjoinLast P).part 0) =
      (P.parts.erase (P.part 0)).image (Finset.map Fin.castSuccEmb) := by
  ext D; simp only [mem_erase, mem_image]
  constructor
  · rintro ⟨hD0, hD⟩
    obtain ⟨z, hzD⟩ := (adjoinLast P).nonempty_of_mem_parts hD
    have hDz : D = (adjoinLast P).part z := ((adjoinLast P).part_eq_of_mem hD hzD).symm
    have hzl : z ≠ Fin.last (a + 1) := by
      rintro rfl
      exact hD0 (hDz.trans (((adjoinLast P).mem_part_iff_part_eq_part (mem_univ _) (mem_univ 0)).1
        (by rw [part_zero_adjoinLast]; exact mem_insert_self _ _)))
    obtain ⟨x, rfl⟩ := Fin.eq_castSucc_of_ne_last hzl
    have hx0 : P.part x ≠ P.part 0 := fun hx0 ↦ hD0 <| hDz.trans <|
      ((adjoinLast P).mem_part_iff_part_eq_part (mem_univ _) (mem_univ 0)).1
        (by rw [mem_part_adjoinLast_iff]; simp [adjoinLastKey, hx0])
    exact ⟨P.part x, ⟨hx0, P.part_mem.2 (mem_univ x)⟩, by rw [hDz, part_adjoinLast_castSucc hx0]⟩
  · rintro ⟨B, ⟨hB0, hB⟩, rfl⟩
    obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
    have hBx : B = P.part x := (P.part_eq_of_mem hB hxB).symm
    have hx0 : P.part x ≠ P.part 0 := hBx ▸ hB0
    rw [hBx, ← part_adjoinLast_castSucc hx0]
    refine ⟨fun h0 ↦ hx0 ?_, (adjoinLast P).part_mem.2 (mem_univ _)⟩
    have hl : Fin.last (a + 1) ∈ (P.part x).map Fin.castSuccEmb := by
      rw [← part_adjoinLast_castSucc hx0, h0, part_zero_adjoinLast]; exact mem_insert_self _ _
    obtain ⟨y, -, hy⟩ := mem_map.1 hl
    exact absurd hy (Fin.castSucc_ne_last y)

private theorem isNoncrossing_adjoinLast {a : ℕ}
    {P : Finpartition (univ : Finset (Fin (a + 1)))} (hP : P.IsNoncrossing) :
    (adjoinLast P).IsNoncrossing := by
  refine Finpartition.isNoncrossing_iff_part.2 fun x _ y _ z hxz w hyw hxy hyz hzw ↦ ?_
  symm; rw [← (adjoinLast P).mem_part_iff_part_eq_part (mem_univ y) (mem_univ x),
    mem_part_adjoinLast_iff]
  rw [mem_part_adjoinLast_iff] at hxz hyw
  obtain ⟨x₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (hxy.trans (hyz.trans hzw)))
  obtain ⟨y₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (hyz.trans hzw))
  obtain ⟨z₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hzw)
  simp only [adjoinLastKey, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc] at hxz hyw ⊢
  rw [Fin.castSucc_lt_castSucc_iff] at hxy hyz
  by_cases hwl : w = Fin.last (a + 1)
  · subst hwl; simp only [↓reduceDIte] at hyw
    rcases (Fin.zero_le x₀).eq_or_lt with rfl | hx0
    · exact hyw.symm
    · exact (hP.part_eq_part (mem_univ 0) (mem_univ x₀) hyw.symm hxz hx0 hxy hyz).symm.trans
        hyw.symm
  · obtain ⟨w₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hwl
    simp only [Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc] at hyw
    rw [Fin.castSucc_lt_castSucc_iff] at hzw
    exact hP.part_eq_part (mem_univ x₀) (mem_univ y₀) hxz hyw hxy hyz hzw

private theorem part_kreweras_adjoinLast_last {a : ℕ}
    (τ₀ : NoncrossingPartition (univ : Finset (Fin (a + 1)))) :
    (kreweras ⟨adjoinLast τ₀.val, isNoncrossing_adjoinLast τ₀.property⟩).val.part (Fin.last (a +
      1)) =
      {Fin.last (a + 1)} := by
  ext z; rw [coe_kreweras, Finpartition.mem_part_kreweras_iff, mem_singleton]
  simp only [mem_univ, true_and]
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, by rintro rfl; simp⟩
  have hlt : z < Fin.last (a + 1) := lt_of_le_of_ne (Fin.le_last z) hne
  have h0l : (0 : Fin (a + 2)) ∈ (adjoinLast τ₀.val).part (Fin.last (a + 1)) := by
    rw [mem_part_adjoinLast_iff]; simp [adjoinLastKey]
  have hmem := h (Fin.last (a + 1)) 0 h0l (by simp [Set.uIoc_of_ge hlt.le, hlt])
  simp [Set.uIoc_of_ge hlt.le] at hmem

private theorem part_kreweras_adjoinLast_castSucc {a : ℕ}
    (τ₀ : NoncrossingPartition (univ : Finset (Fin (a + 1)))) (x : Fin (a + 1)) :
    (kreweras ⟨adjoinLast τ₀.val, isNoncrossing_adjoinLast τ₀.property⟩).val.part x.castSucc =
      ((kreweras τ₀).val.part x).map Fin.castSuccEmb := by
  ext z; rw [mem_map]
  by_cases hz : z = Fin.last (a + 1)
  · subst hz
    refine ⟨fun h ↦ ?_, fun ⟨u, _, hu⟩ ↦ absurd hu (Fin.castSucc_ne_last u)⟩
    have h' := (kreweras ⟨adjoinLast τ₀.val,
      isNoncrossing_adjoinLast τ₀.property⟩).val.mem_part_comm.1 h
    rw [part_kreweras_adjoinLast_last, mem_singleton] at h'
    exact absurd h' (Fin.castSucc_ne_last x)
  · obtain ⟨y, rfl⟩ := Fin.eq_castSucc_of_ne_last hz
    simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right, coe_kreweras,
      Finpartition.mem_part_kreweras_iff, mem_univ, true_and]
    have huIoc (u : Fin (a + 1)) :
        u.castSucc ∈ Set.uIoc x.castSucc y.castSucc ↔ u ∈ Set.uIoc x y := by
      simp [Set.mem_uIoc]
    constructor
    · intro h u v hv hu
      have huv : v.castSucc ∈ (adjoinLast τ₀.val).part u.castSucc := by
        rw [mem_part_adjoinLast_iff]
        simp only [adjoinLastKey, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]
        exact ((τ₀.val.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)).1 hv).symm
      exact (huIoc v).1 (h u.castSucc v.castSucc huv ((huIoc u).2 hu))
    · intro h u v hv hu
      have hul : u ≠ Fin.last (a + 1) := by
        rintro rfl
        rcases Set.mem_uIoc.1 hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
          exact absurd (lt_of_le_of_lt h2 (Fin.castSucc_lt_last _)) (lt_irrefl _)
      obtain ⟨u₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hul
      have hu₀ : u₀ ∈ Set.uIoc x y := (huIoc u₀).1 hu
      rw [mem_part_adjoinLast_iff] at hv
      simp only [adjoinLastKey, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc] at hv
      by_cases hvl : v = Fin.last (a + 1)
      · subst hvl; simp only [↓reduceDIte] at hv
        have h0u : (0 : Fin (a + 1)) ∈ τ₀.val.part u₀ := hv ▸ τ₀.val.mem_part_self.2 (mem_univ 0)
        have h0_mem := h u₀ 0 h0u hu₀
        simp [Set.mem_uIoc] at h0_mem
      · obtain ⟨v₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hvl
        simp only [Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc] at hv
        exact (huIoc v₀).2
          (h u₀ v₀ ((τ₀.val.mem_part_iff_part_eq_part (mem_univ v₀) (mem_univ u₀)).2 hv.symm) hu₀)

private theorem parts_kreweras_adjoinLast {a : ℕ}
    (τ₀ : NoncrossingPartition (univ : Finset (Fin (a + 1)))) :
    (kreweras ⟨adjoinLast τ₀.val, isNoncrossing_adjoinLast τ₀.property⟩).val.parts =
      insert {Fin.last (a + 1)} ((kreweras τ₀).val.parts.image (Finset.map Fin.castSuccEmb)) := by
  let K := (kreweras ⟨adjoinLast τ₀.val, isNoncrossing_adjoinLast τ₀.property⟩).val
  ext D; simp only [mem_insert, mem_image]
  constructor
  · intro hD
    obtain ⟨z, hzD⟩ := K.nonempty_of_mem_parts hD
    have hDz : D = K.part z := (K.part_eq_of_mem hD hzD).symm
    by_cases hz : z = Fin.last (a + 1)
    · subst hz; exact Or.inl (hDz.trans (part_kreweras_adjoinLast_last τ₀))
    · obtain ⟨x, rfl⟩ := Fin.eq_castSucc_of_ne_last hz
      exact Or.inr ⟨(kreweras τ₀).val.part x, (kreweras τ₀).val.part_mem.2 (mem_univ x),
        (part_kreweras_adjoinLast_castSucc τ₀ x).symm.trans hDz.symm⟩
  · rintro (rfl | ⟨B, hB, rfl⟩)
    · rw [← part_kreweras_adjoinLast_last τ₀]; exact K.part_mem.2 (mem_univ _)
    · obtain ⟨x, hxB⟩ := (kreweras τ₀).val.nonempty_of_mem_parts hB
      rw [← (kreweras τ₀).val.part_eq_of_mem hB hxB, ← part_kreweras_adjoinLast_castSucc τ₀ x]
      exact K.part_mem.2 (mem_univ _)

private def adjoinLastNC {a : ℕ} (τ₀ : NoncrossingPartition (univ : Finset (Fin (a + 1)))) :
    {τ : NoncrossingPartition (univ : Finset (Fin (a + 2))) // Fin.last (a + 1) ∈ τ.val.part 0} :=
  ⟨⟨adjoinLast τ₀.val, isNoncrossing_adjoinLast τ₀.property⟩, by
    change Fin.last (a + 1) ∈ (adjoinLast τ₀.val).part 0
    rw [part_zero_adjoinLast]; exact mem_insert_self _ _⟩

private theorem bijective_adjoinLastNC (a : ℕ) :
    Function.Bijective (adjoinLastNC (a := a)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro τ₁ τ₂ h
    have hp : adjoinLast τ₁.val = adjoinLast τ₂.val := congrArg (fun x ↦ x.val.val) h
    refine Subtype.ext <| Finpartition.ext_of_part fun x _ ↦ ?_
    ext y
    have hmem (τ₀ : NoncrossingPartition (univ : Finset (Fin (a + 1)))) :
        y ∈ τ₀.val.part x ↔ y.castSucc ∈ (adjoinLast τ₀.val).part x.castSucc := by
      rw [mem_part_adjoinLast_iff]
      simp only [adjoinLastKey, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]
      exact ⟨fun h ↦ ((τ₀.val.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).1 h).symm,
        fun h ↦ (τ₀.val.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).2 h.symm⟩
    rw [hmem τ₁, hmem τ₂, hp]
  · rw [card_fin_eq_catalan, card_last_mem_part_zero]

private def embL (m : ℕ) (k : Fin (m + 1)) : Fin (k.val + 1) ↪ Fin (m + 1) :=
  Fin.castLEEmb (Nat.succ_le_of_lt k.isLt)

private def embR (m : ℕ) (k : Fin (m + 1)) : Fin (m - k.val + 1) ↪ Fin (m + 1) :=
  (Fin.natAddEmb k.val).trans (finCongr (by omega)).toEmbedding

@[simp] private theorem val_embL (m : ℕ) (k : Fin (m + 1)) (x : Fin (k.val + 1)) :
    (embL m k x).val = x.val := rfl

@[simp] private theorem val_embR (m : ℕ) (k : Fin (m + 1)) (u : Fin (m - k.val + 1)) :
    (embR m k u).val = k.val + u.val := rfl

private def juxtMaxKey {m : ℕ} (k : Fin (m + 1))
    (P : Finpartition (univ : Finset (Fin (k.val + 1))))
    (Q : Finpartition (univ : Finset (Fin (m - k.val + 1))))
    (z : Fin (m + 1)) : Finset (Fin (k.val + 1)) ⊕ Finset (Fin (m - k.val + 1)) :=
  if hz : z.val ≤ k.val then Sum.inl (P.part ⟨z.val, Nat.lt_succ_of_le hz⟩)
  else Sum.inr (Q.part ⟨z.val - k.val, by omega⟩)

private def juxtMax {m : ℕ} (k : Fin (m + 1))
    (P : Finpartition (univ : Finset (Fin (k.val + 1))))
    (Q : Finpartition (univ : Finset (Fin (m - k.val + 1)))) :
    Finpartition (univ : Finset (Fin (m + 1))) :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker (juxtMaxKey k P Q))
    fun x y ↦ decEq (juxtMaxKey k P Q x) (juxtMaxKey k P Q y)

private theorem mem_part_juxtMax_iff {m : ℕ} (k : Fin (m + 1))
    (P : Finpartition (univ : Finset (Fin (k.val + 1))))
    (Q : Finpartition (univ : Finset (Fin (m - k.val + 1)))) {x y : Fin (m + 1)} :
    y ∈ (juxtMax k P Q).part x ↔ juxtMaxKey k P Q x = juxtMaxKey k P Q y := by
  let : DecidableRel (Setoid.ker (juxtMaxKey k P Q)).r :=
    fun u v ↦ decEq (juxtMaxKey k P Q u) (juxtMaxKey k P Q v)
  rw [juxtMax]; exact Finpartition.mem_part_ofSetoid_iff_rel

private theorem part_juxtMax_embL {m : ℕ} (k : Fin (m + 1))
    (P : Finpartition (univ : Finset (Fin (k.val + 1))))
    (Q : Finpartition (univ : Finset (Fin (m - k.val + 1)))) (x : Fin (k.val + 1)) :
    (juxtMax k P Q).part (embL m k x) = (P.part x).map (embL m k) := by
  ext z; rw [mem_part_juxtMax_iff, mem_map]
  have hx : juxtMaxKey k P Q (embL m k x) = Sum.inl (P.part x) := by
    simp [juxtMaxKey, Nat.le_of_lt_succ x.isLt]
  rw [hx]; by_cases hz : z.val ≤ k.val
  · let y : Fin (k.val + 1) := ⟨z.val, Nat.lt_succ_of_le hz⟩
    have hzy : embL m k y = z := Fin.ext rfl
    simp only [juxtMaxKey, hz, ↓reduceDIte, Sum.inl.injEq]
    exact ⟨fun hy ↦ ⟨y, (P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).2 hy.symm, hzy⟩,
      fun ⟨y', hy', hy'z⟩ ↦ by
        obtain rfl : y' = y := (embL m k).injective (hy'z.trans hzy.symm)
        exact ((P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).1 hy').symm⟩
  · simp only [juxtMaxKey, hz, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨y, -, rfl⟩
    exact hz (Nat.le_of_lt_succ y.isLt)

private theorem part_juxtMax_embR {m : ℕ} (k : Fin (m + 1))
    (P : Finpartition (univ : Finset (Fin (k.val + 1))))
    {Q : Finpartition (univ : Finset (Fin (m - k.val + 1)))}
    (hQ0 : ({0} : Finset (Fin (m - k.val + 1))) ∈ Q.parts)
    {u : Fin (m - k.val + 1)} (hu : u ≠ 0) :
    (juxtMax k P Q).part (embR m k u) = (Q.part u).map (embR m k) := by
  have hu_pos : 0 < u.val := Fin.pos_iff_ne_zero.2 hu
  ext z; rw [mem_part_juxtMax_iff, mem_map]
  have hku : ¬ (embR m k u).val ≤ k.val := by simp; omega
  have hkey_u : juxtMaxKey k P Q (embR m k u) = Sum.inr (Q.part u) := by
    simp only [juxtMaxKey, hku, ↓reduceDIte, Sum.inr.injEq]; congr 1; ext; simp
  rw [hkey_u]; by_cases hz : z.val ≤ k.val
  · simp only [juxtMaxKey, hz, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨v, hv, rfl⟩
    have hv0 : v = 0 := Fin.ext (by simp at hz; omega)
    have hu0_mem : u ∈ Q.part 0 := Q.mem_part_comm.1 (hv0 ▸ hv)
    exact hu (mem_singleton.1 ((Q.part_eq_of_mem hQ0 (mem_singleton_self 0)) ▸ hu0_mem))
  · let v : Fin (m - k.val + 1) := ⟨z.val - k.val, by omega⟩
    have hzv : embR m k v = z := Fin.ext (by simp [v]; omega)
    simp only [juxtMaxKey, hz, ↓reduceDIte, Sum.inr.injEq]
    exact ⟨fun hv ↦ ⟨v, (Q.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)).2 hv.symm, hzv⟩,
      fun ⟨v', hv', hv'z⟩ ↦ by
        obtain rfl : v' = v := (embR m k).injective (hv'z.trans hzv.symm)
        exact ((Q.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)).1 hv').symm⟩

private theorem parts_juxtMax {m : ℕ} (k : Fin (m + 1))
    (P : Finpartition (univ : Finset (Fin (k.val + 1))))
    {Q : Finpartition (univ : Finset (Fin (m - k.val + 1)))}
    (hQ0 : ({0} : Finset (Fin (m - k.val + 1))) ∈ Q.parts) :
    (juxtMax k P Q).parts =
      P.parts.image (Finset.map (embL m k)) ∪
        (Q.parts.erase {0}).image (Finset.map (embR m k)) := by
  ext D; simp only [mem_union, mem_image, mem_erase]
  constructor
  · intro hD
    obtain ⟨z, hzD⟩ := (juxtMax k P Q).nonempty_of_mem_parts hD
    have hDz : D = (juxtMax k P Q).part z := ((juxtMax k P Q).part_eq_of_mem hD hzD).symm
    by_cases hz : z.val ≤ k.val
    · let x : Fin (k.val + 1) := ⟨z.val, Nat.lt_succ_of_le hz⟩
      have hzx : embL m k x = z := Fin.ext rfl
      exact Or.inl ⟨P.part x, P.part_mem.2 (mem_univ x), by rw [hDz, ← hzx, part_juxtMax_embL]⟩
    · let u : Fin (m - k.val + 1) := ⟨z.val - k.val, by omega⟩
      have hu0 : u ≠ 0 := fun h ↦ by have := congrArg Fin.val h; dsimp [u] at this; omega
      have hzu : embR m k u = z := Fin.ext (by simp [u]; omega)
      have hQu0 : Q.part u ≠ {0} := fun h ↦
        hu0 (mem_singleton.1 (h ▸ Q.mem_part_self.2 (mem_univ u)))
      exact Or.inr ⟨Q.part u, ⟨hQu0, Q.part_mem.2 (mem_univ u)⟩,
        by rw [hDz, ← hzu, part_juxtMax_embR k P hQ0 hu0]⟩
  · rintro (⟨B, hB, rfl⟩ | ⟨B, ⟨hB0, hB⟩, rfl⟩)
    · obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
      rw [← P.part_eq_of_mem hB hxB, ← part_juxtMax_embL k P Q x]
      exact (juxtMax k P Q).part_mem.2 (mem_univ _)
    · obtain ⟨u, huB⟩ := Q.nonempty_of_mem_parts hB
      have hu0 : u ≠ 0 := fun h ↦ hB0 (Q.eq_of_mem_parts hB hQ0 (h ▸ huB) (mem_singleton_self 0))
      rw [← Q.part_eq_of_mem hB huB, ← part_juxtMax_embR k P hQ0 hu0]
      exact (juxtMax k P Q).part_mem.2 (mem_univ _)

private theorem disjoint_juxtMax {m : ℕ} (k : Fin (m + 1))
    (P : Finpartition (univ : Finset (Fin (k.val + 1))))
    (Q : Finpartition (univ : Finset (Fin (m - k.val + 1))))
    (hQ0 : ({0} : Finset (Fin (m - k.val + 1))) ∈ Q.parts) :
    Disjoint (P.parts.image (Finset.map (embL m k)))
      ((Q.parts.erase {0}).image (Finset.map (embR m k))) := by
  refine disjoint_left.2 fun D hDL hDR ↦ ?_
  obtain ⟨B, _, rfl⟩ := mem_image.1 hDL
  obtain ⟨E, hE, hBE⟩ := mem_image.1 hDR
  obtain ⟨u, hu⟩ := Q.nonempty_of_mem_parts (mem_erase.1 hE).2
  have hu0 : u ≠ 0 := fun h ↦
    (mem_erase.1 hE).1 (Q.eq_of_mem_parts (mem_erase.1 hE).2 hQ0 (h ▸ hu) (mem_singleton_self 0))
  obtain ⟨x, -, hxu⟩ := mem_map.1 (hBE ▸ mem_map_of_mem (embR m k) hu)
  have hval := congrArg Fin.val hxu
  have := Fin.pos_iff_ne_zero.2 hu0; have := x.isLt; simp at hval; omega

private theorem part_zero_juxtMax {m : ℕ} (k : Fin (m + 1))
    (P : Finpartition (univ : Finset (Fin (k.val + 1))))
    (Q : Finpartition (univ : Finset (Fin (m - k.val + 1)))) :
    (juxtMax k P Q).part 0 = (P.part 0).map (embL m k) := by
  have h0 : embL m k 0 = 0 := Fin.ext rfl
  rw [← h0, part_juxtMax_embL]

private theorem max_part_zero_juxtMax {m : ℕ} (k : Fin (m + 1))
    {P : Finpartition (univ : Finset (Fin (k.val + 1)))} (hP : Fin.last k.val ∈ P.part 0)
    (Q : Finpartition (univ : Finset (Fin (m - k.val + 1)))) :
    ((juxtMax k P Q).part 0).max' ((juxtMax k P Q).part_nonempty.2 (mem_univ 0)) = k := by
  refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_) (le_max' _ _ ?_)
  · rw [part_zero_juxtMax] at hz
    obtain ⟨x, -, rfl⟩ := mem_map.1 hz
    exact Fin.le_def.2 (Nat.le_of_lt_succ x.isLt)
  · rw [part_zero_juxtMax, mem_map]
    exact ⟨Fin.last k.val, hP, Fin.ext rfl⟩

private theorem isNoncrossing_juxtMax {m : ℕ} (k : Fin (m + 1))
    {P : Finpartition (univ : Finset (Fin (k.val + 1)))}
    {Q : Finpartition (univ : Finset (Fin (m - k.val + 1)))}
    (hP : P.IsNoncrossing) (hQ : Q.IsNoncrossing) :
    (juxtMax k P Q).IsNoncrossing := by
  refine Finpartition.isNoncrossing_iff_part.2 fun a _ b _ c hac d hbd hab hbc hcd ↦ ?_
  symm; rw [← (juxtMax k P Q).mem_part_iff_part_eq_part (mem_univ b) (mem_univ a),
    mem_part_juxtMax_iff]
  rw [mem_part_juxtMax_iff] at hac hbd
  by_cases hc : c.val ≤ k.val
  · have hb : b.val ≤ k.val := le_trans (le_of_lt hbc) hc
    have ha : a.val ≤ k.val := le_trans (le_of_lt hab) hb
    simp only [juxtMaxKey, ha, hb, hc, ↓reduceDIte, Sum.inl.injEq] at hac hbd ⊢
    by_cases hd : d.val ≤ k.val
    · simp only [hd, ↓reduceDIte, Sum.inl.injEq] at hbd
      exact hP.part_eq_part (mem_univ _) (mem_univ _) hac hbd hab hbc hcd
    · simp only [hd, ↓reduceDIte, reduceCtorEq] at hbd
  · by_cases ha : a.val ≤ k.val
    · simp only [juxtMaxKey, ha, hc, ↓reduceDIte, reduceCtorEq] at hac
    · have hb : ¬ b.val ≤ k.val := fun h ↦ ha (le_trans (le_of_lt hab) h)
      have hd : ¬ d.val ≤ k.val := fun h ↦ hc (le_trans (le_of_lt hcd) h)
      simp only [juxtMaxKey, ha, hb, hc, hd, ↓reduceDIte, Sum.inr.injEq] at hac hbd ⊢
      exact hQ.part_eq_part (mem_univ _) (mem_univ _) hac hbd
        (by rw [Fin.lt_def] at hab ⊢; dsimp; omega)
        (by rw [Fin.lt_def] at hbc ⊢; dsimp; omega)
        (by rw [Fin.lt_def] at hcd ⊢; dsimp; omega)

private theorem uIoc_embL {m : ℕ} (k : Fin (m + 1)) (a x y : Fin (k.val + 1)) :
    embL m k a ∈ Set.uIoc (embL m k x) (embL m k y) ↔ a ∈ Set.uIoc x y := by
  simp only [Set.mem_uIoc, Fin.lt_def, Fin.le_def, val_embL]

private theorem uIoc_embR {m : ℕ} (k : Fin (m + 1)) (a u v : Fin (m - k.val + 1)) :
    embR m k a ∈ Set.uIoc (embR m k u) (embR m k v) ↔ a ∈ Set.uIoc u v := by
  simp only [Set.mem_uIoc, Fin.lt_def, Fin.le_def, val_embR]; omega

private theorem part_kreweras_juxtMax_embL {m : ℕ} (k : Fin (m + 1))
    (τ : NoncrossingPartition (univ : Finset (Fin (k.val + 1))))
    (hτ : Fin.last k.val ∈ τ.val.part 0)
    (σ : NoncrossingPartition (univ : Finset (Fin (m - k.val + 1))))
    {x : Fin (k.val + 1)} (hx : x ≠ Fin.last k.val) :
    (kreweras ⟨juxtMax k τ.val σ.val,
      isNoncrossing_juxtMax k τ.property σ.property⟩).val.part (embL m k x) =
      ((kreweras τ).val.part x).map (embL m k) := by
  have hxk : x.val < k.val := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) (fun h ↦ hx (Fin.ext h))
  ext z; rw [coe_kreweras, Finpartition.mem_part_kreweras_iff, mem_map]
  simp only [mem_univ, true_and]
  by_cases hz : z.val < k.val
  · let y : Fin (k.val + 1) := ⟨z.val, by omega⟩
    have hzy : embL m k y = z := Fin.ext rfl
    constructor
    · intro h
      refine ⟨y, ?_, hzy⟩
      rw [coe_kreweras, Finpartition.mem_part_kreweras_iff]
      refine ⟨mem_univ x, mem_univ y, fun a b hb ha ↦ ?_⟩
      have hab : embL m k b ∈ (juxtMax k τ.val σ.val).part (embL m k a) := by
        rw [mem_part_juxtMax_iff]
        simp [juxtMaxKey, Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ b.isLt,
          ((τ.val.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)).1 hb).symm]
      have hb' := h (embL m k a) (embL m k b) hab (hzy ▸ (uIoc_embL k a x y).2 ha)
      exact (uIoc_embL k b x y).1 (hzy.symm ▸ hb')
    · rintro ⟨y', hy', hy'z⟩
      obtain rfl : y' = y := (embL m k).injective (hy'z.trans hzy.symm)
      rw [coe_kreweras, Finpartition.mem_part_kreweras_iff] at hy'
      intro a b hb ha; have hak : a.val ≤ k.val := by
        rw [← hzy, Set.mem_uIoc] at ha
        rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [Fin.le_def] at h2; dsimp [y] at h2; omega)
      rw [mem_part_juxtMax_iff] at hb
      have hbk : b.val ≤ k.val := by by_contra hbk; simp [juxtMaxKey, hak, hbk] at hb
      simp only [juxtMaxKey, hak, hbk, ↓reduceDIte, Sum.inl.injEq] at hb
      let a₀ : Fin (k.val + 1) := ⟨a.val, Nat.lt_succ_of_le hak⟩
      let b₀ : Fin (k.val + 1) := ⟨b.val, Nat.lt_succ_of_le hbk⟩
      have ha₀ : a₀ ∈ Set.uIoc x y := (uIoc_embL k a₀ x y).1 (hzy.symm ▸ ha)
      have hb₀ := hy'.2.2 a₀ b₀
        ((τ.val.mem_part_iff_part_eq_part (mem_univ b₀) (mem_univ a₀)).2 hb.symm) ha₀
      exact hzy ▸ (uIoc_embL k b₀ x y).2 hb₀
  · constructor
    · intro h
      exfalso; have hk0 : (0 : Fin (m + 1)) ∈ (juxtMax k τ.val σ.val).part k := by
        rw [mem_part_juxtMax_iff]
        simp only [juxtMaxKey, le_rfl, Fin.val_zero, Nat.zero_le, ↓reduceDIte, Sum.inl.injEq]
        exact (τ.val.mem_part_iff_part_eq_part (mem_univ (Fin.last k.val)) (mem_univ 0)).1 hτ
      have hk_in : k ∈ Set.uIoc (embL m k x) z := by
        rw [Set.uIoc_of_le (by rw [Fin.le_def]; dsimp; omega)]
        exact ⟨by rw [Fin.lt_def]; exact hxk, by rw [Fin.le_def]; omega⟩
      have h0_in := h k 0 hk0 hk_in
      rw [Set.uIoc_of_le (by rw [Fin.le_def]; dsimp; omega)] at h0_in
      exact Fin.not_lt_zero _ h0_in.1
    · rintro ⟨y, hy, rfl⟩
      have hyl : y = Fin.last k.val := Fin.ext (by have := y.isLt; simp at hz ⊢; omega)
      subst hyl; rw [coe_kreweras, Finpartition.mem_part_kreweras_iff] at hy
      have hk_in : Fin.last k.val ∈ Set.uIoc x (Fin.last k.val) := by
        rw [Set.uIoc_of_le (Fin.le_last x)]
        exact ⟨Fin.lt_def.2 hxk, le_rfl⟩
      have h0_in := hy.2.2 (Fin.last k.val) 0 (τ.val.mem_part_comm.1 hτ) hk_in
      rw [Set.uIoc_of_le (Fin.le_last x)] at h0_in
      exact absurd h0_in.1 (Fin.not_lt_zero _)

private theorem part_kreweras_juxtMax_embR {m : ℕ} (k : Fin (m + 1))
    (τ : NoncrossingPartition (univ : Finset (Fin (k.val + 1))))
    (hτ : Fin.last k.val ∈ τ.val.part 0)
    (σ : NoncrossingPartition (univ : Finset (Fin (m - k.val + 1))))
    (hσ : ({0} : Finset (Fin (m - k.val + 1))) ∈ σ.val.parts)
    (u : Fin (m - k.val + 1)) :
    (kreweras ⟨juxtMax k τ.val σ.val,
      isNoncrossing_juxtMax k τ.property σ.property⟩).val.part (embR m k u) =
      ((kreweras σ).val.part u).map (embR m k) := by
  ext z; by_cases hz : z.val < k.val
  · let x : Fin (k.val + 1) := ⟨z.val, by omega⟩
    have hzx : embL m k x = z := Fin.ext rfl
    have hxl : x ≠ Fin.last k.val := fun h ↦ by have := congrArg Fin.val h; dsimp [x] at this; omega
    constructor
    · intro h
      have h' := (kreweras ⟨juxtMax k τ.val σ.val,
        isNoncrossing_juxtMax k τ.property σ.property⟩).val.mem_part_comm.1
        (hzx ▸ h)
      rw [part_kreweras_juxtMax_embL k τ hτ σ hxl, mem_map] at h'
      obtain ⟨y, hy, hyu⟩ := h'
      have hval := congrArg Fin.val hyu
      have hyl : y = Fin.last k.val := Fin.ext (by
        have := y.isLt; simp only [val_embL, val_embR, Fin.val_last] at hval ⊢; omega)
      subst hyl; rw [coe_kreweras, Finpartition.mem_part_kreweras_iff] at hy
      have hk_in : Fin.last k.val ∈ Set.uIoc x (Fin.last k.val) := by
        rw [Set.uIoc_of_le (Fin.le_last x)]
        exact ⟨Fin.lt_def.2 hz, le_rfl⟩
      have h0_in := hy.2.2 (Fin.last k.val) 0 (τ.val.mem_part_comm.1 hτ) hk_in
      rw [Set.uIoc_of_le (Fin.le_last x)] at h0_in
      exact absurd h0_in.1 (Fin.not_lt_zero _)
    · rw [mem_map]; rintro ⟨v, -, rfl⟩; simp at hz
  · let v : Fin (m - k.val + 1) := ⟨z.val - k.val, by omega⟩
    have hzv : embR m k v = z := Fin.ext (by simp [v]; omega)
    rw [coe_kreweras, Finpartition.mem_part_kreweras_iff, mem_map]
    simp only [mem_univ, true_and]
    constructor
    · intro h
      refine ⟨v, ?_, hzv⟩
      rw [coe_kreweras, Finpartition.mem_part_kreweras_iff]
      refine ⟨mem_univ u, mem_univ v, fun a b hb ha ↦ ?_⟩
      have ha0 : a ≠ 0 := by rintro rfl; simp [Set.mem_uIoc] at ha
      have hb0 : b ≠ 0 := fun h0 ↦
        ha0 (mem_singleton.1 ((σ.val.part_eq_of_mem hσ (mem_singleton_self 0)) ▸
          (σ.val.mem_part_comm.1 (h0 ▸ hb))))
      have ha_pos := Fin.pos_iff_ne_zero.2 ha0
      have hb_pos := Fin.pos_iff_ne_zero.2 hb0
      have hab : embR m k b ∈ (juxtMax k τ.val σ.val).part (embR m k a) := by
        rw [mem_part_juxtMax_iff]
        have hka : ¬ (embR m k a).val ≤ k.val := by simp; omega
        have hkb : ¬ (embR m k b).val ≤ k.val := by simp; omega
        simp only [juxtMaxKey, hka, hkb, ↓reduceDIte, Sum.inr.injEq]
        have ha_eq : (⟨(embR m k a).val - k.val, by omega⟩ : Fin (m - k.val + 1)) = a := by
          ext; simp
        have hb_eq : (⟨(embR m k b).val - k.val, by omega⟩ : Fin (m - k.val + 1)) = b := by
          ext; simp
        rw [ha_eq, hb_eq]
        exact ((σ.val.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)).1 hb).symm
      have hb' := h (embR m k a) (embR m k b) hab (hzv ▸ (uIoc_embR k a u v).2 ha)
      exact (uIoc_embR k b u v).1 (hzv.symm ▸ hb')
    · rintro ⟨v', hv', hv'z⟩
      obtain rfl : v' = v := (embR m k).injective (hv'z.trans hzv.symm)
      rw [coe_kreweras, Finpartition.mem_part_kreweras_iff] at hv'
      intro a b hb ha; have hak : ¬ a.val ≤ k.val := by
        rw [← hzv, Set.mem_uIoc] at ha
        rcases ha with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [Fin.lt_def] at h1; simp at h1; omega)
      rw [mem_part_juxtMax_iff] at hb
      have hbk : ¬ b.val ≤ k.val := by intro hbk; simp [juxtMaxKey, hak, hbk] at hb
      simp only [juxtMaxKey, hak, hbk, ↓reduceDIte, Sum.inr.injEq] at hb
      let a₀ : Fin (m - k.val + 1) := ⟨a.val - k.val, by omega⟩
      let b₀ : Fin (m - k.val + 1) := ⟨b.val - k.val, by omega⟩
      have haa₀ : embR m k a₀ = a := Fin.ext (by simp [a₀]; omega)
      have hbb₀ : embR m k b₀ = b := Fin.ext (by simp [b₀]; omega)
      have ha₀ : a₀ ∈ Set.uIoc u v := (uIoc_embR k a₀ u v).1 (haa₀.symm ▸ hzv.symm ▸ ha)
      have hb₀ := hv'.2.2 a₀ b₀
        ((σ.val.mem_part_iff_part_eq_part (mem_univ b₀) (mem_univ a₀)).2 hb.symm) ha₀
      exact hbb₀ ▸ hzv ▸ (uIoc_embR k b₀ u v).2 hb₀

private theorem disjoint_kreweras_juxtMax {m : ℕ} (k : Fin (m + 1))
    (τ : NoncrossingPartition (univ : Finset (Fin (k.val + 1))))
    (hτ : Fin.last k.val ∈ τ.val.part 0)
    (σ : NoncrossingPartition (univ : Finset (Fin (m - k.val + 1)))) :
    Disjoint (((kreweras τ).val.parts.erase {Fin.last k.val}).image (Finset.map (embL m k)))
      ((kreweras σ).val.parts.image (Finset.map (embR m k))) := by
  have hlast : ({Fin.last k.val} : Finset (Fin (k.val + 1))) ∈ (kreweras τ).val.parts :=
    (last_mem_part_zero_iff_singleton_last_mem_kreweras τ).1 hτ
  refine disjoint_left.2 fun D hDL hDR ↦ ?_
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hDL
  obtain ⟨_, _, hBC⟩ := mem_image.1 hDR
  obtain ⟨x, hx⟩ := (kreweras τ).val.nonempty_of_mem_parts (mem_erase.1 hB).2
  have hxl : x ≠ Fin.last k.val := fun h ↦
    (mem_erase.1 hB).1 ((kreweras τ).val.eq_of_mem_parts (mem_erase.1 hB).2 hlast (h ▸ hx)
      (mem_singleton_self _))
  obtain ⟨u, -, hxu⟩ := mem_map.1 (hBC ▸ mem_map_of_mem (embL m k) hx)
  have hval := congrArg Fin.val hxu
  have := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) (fun h ↦ hxl (Fin.ext h))
  simp at hval; omega

private theorem parts_kreweras_juxtMax {m : ℕ} (k : Fin (m + 1))
    (τ : NoncrossingPartition (univ : Finset (Fin (k.val + 1))))
    (hτ : Fin.last k.val ∈ τ.val.part 0)
    (σ : NoncrossingPartition (univ : Finset (Fin (m - k.val + 1))))
    (hσ : ({0} : Finset (Fin (m - k.val + 1))) ∈ σ.val.parts) :
    (kreweras ⟨juxtMax k τ.val σ.val, isNoncrossing_juxtMax k τ.property σ.property⟩).val.parts =
      ((kreweras τ).val.parts.erase {Fin.last k.val}).image (Finset.map (embL m k)) ∪
        (kreweras σ).val.parts.image (Finset.map (embR m k)) := by
  let K := (kreweras ⟨juxtMax k τ.val σ.val, isNoncrossing_juxtMax k τ.property σ.property⟩).val
  have hlast : ({Fin.last k.val} : Finset (Fin (k.val + 1))) ∈ (kreweras τ).val.parts :=
    (last_mem_part_zero_iff_singleton_last_mem_kreweras τ).1 hτ
  ext D; simp only [mem_union, mem_image, mem_erase]
  constructor
  · intro hD
    obtain ⟨z, hzD⟩ := K.nonempty_of_mem_parts hD
    have hDz : D = K.part z := (K.part_eq_of_mem hD hzD).symm
    by_cases hz : z.val < k.val
    · let x : Fin (k.val + 1) := ⟨z.val, by omega⟩
      have hzx : embL m k x = z := Fin.ext rfl
      have hxl : x ≠ Fin.last k.val := fun h ↦ by
        have := congrArg Fin.val h; dsimp [x] at this; omega
      have hKx : (kreweras τ).val.part x ≠ {Fin.last k.val} := fun h ↦
        hxl (mem_singleton.1 (h ▸ (kreweras τ).val.mem_part_self.2 (mem_univ x)))
      exact Or.inl ⟨(kreweras τ).val.part x, ⟨hKx, (kreweras τ).val.part_mem.2 (mem_univ x)⟩,
        by rw [hDz, ← hzx, part_kreweras_juxtMax_embL k τ hτ σ hxl]⟩
    · let u : Fin (m - k.val + 1) := ⟨z.val - k.val, by omega⟩
      have hzu : embR m k u = z := Fin.ext (by simp [u]; omega)
      exact Or.inr ⟨(kreweras σ).val.part u, (kreweras σ).val.part_mem.2 (mem_univ u),
        by rw [hDz, ← hzu, part_kreweras_juxtMax_embR k τ hτ σ hσ u]⟩
  · rintro (⟨B, ⟨hBl, hB⟩, rfl⟩ | ⟨B, hB, rfl⟩)
    · obtain ⟨x, hxB⟩ := (kreweras τ).val.nonempty_of_mem_parts hB
      have hxl : x ≠ Fin.last k.val := fun h ↦
        hBl ((kreweras τ).val.eq_of_mem_parts hB hlast (h ▸ hxB) (mem_singleton_self _))
      rw [← (kreweras τ).val.part_eq_of_mem hB hxB, ← part_kreweras_juxtMax_embL k τ hτ σ hxl]
      exact K.part_mem.2 (mem_univ _)
    · obtain ⟨u, huB⟩ := (kreweras σ).val.nonempty_of_mem_parts hB
      rw [← (kreweras σ).val.part_eq_of_mem hB huB, ← part_kreweras_juxtMax_embR k τ hτ σ hσ u]
      exact K.part_mem.2 (mem_univ _)

private def sigmaJuxtMax (m : ℕ)
    (w : (k : Fin (m + 1)) ×
      ({τ : NoncrossingPartition (univ : Finset (Fin (k.val +
        1))) // Fin.last k.val ∈ τ.val.part 0} ×
       {σ : NoncrossingPartition (univ : Finset (Fin (m - k.val + 1))) //
         ({0} : Finset (Fin (m - k.val + 1))) ∈ σ.val.parts})) :
    NoncrossingPartition (univ : Finset (Fin (m + 1))) :=
  ⟨juxtMax w.1 w.2.1.val.val w.2.2.val.val,
    isNoncrossing_juxtMax w.1 w.2.1.val.property w.2.2.val.property⟩

private theorem bijective_sigmaJuxtMax (m : ℕ) :
    Function.Bijective (sigmaJuxtMax m) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨k₁, τ₁, σ₁⟩ ⟨k₂, τ₂, σ₂⟩ h
    have hk : k₁ = k₂ := by
      have hmax := congrArg (fun π : NoncrossingPartition (univ : Finset (Fin (m + 1))) ↦
        (π.val.part 0).max' (π.val.part_nonempty.2 (mem_univ 0))) h
      simpa only [sigmaJuxtMax, max_part_zero_juxtMax _ τ₁.property,
        max_part_zero_juxtMax _ τ₂.property]
        using hmax
    subst hk
    have hp : juxtMax k₁ τ₁.val.val σ₁.val.val = juxtMax k₁ τ₂.val.val σ₂.val.val :=
      congrArg Subtype.val h
    have hτ : τ₁ = τ₂ := by
      refine Subtype.ext <| Subtype.ext <| Finpartition.ext_of_part fun x _ ↦ ?_
      have heq := congrArg (fun P ↦ P.part (embL m k₁ x)) hp
      rw [part_juxtMax_embL, part_juxtMax_embL] at heq
      exact Finset.map_injective _ heq
    have hσ : σ₁ = σ₂ := by
      refine Subtype.ext <| Subtype.ext <| Finpartition.ext_of_part fun u _ ↦ ?_
      by_cases hu0 : u = 0
      · subst hu0
        rw [σ₁.val.val.part_eq_of_mem σ₁.property (mem_singleton_self 0),
          σ₂.val.val.part_eq_of_mem σ₂.property (mem_singleton_self 0)]
      · have heq := congrArg (fun P ↦ P.part (embR m k₁ u)) hp
        rw [part_juxtMax_embR k₁ _ σ₁.property hu0, part_juxtMax_embR k₁ _ σ₂.property hu0] at heq
        exact Finset.map_injective _ heq
    exact Sigma.ext rfl (heq_of_eq (Prod.ext hτ hσ))
  · rw [Fintype.card_sigma, card_fin_eq_catalan, catalan_succ',
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ catalan i * catalan j),
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.card_prod, card_last_mem_part_zero, card_singleton_zero_mem_parts]

private theorem coeff_boxedSingletonSeries_succ_eq_sum_subtype (n : ℕ) (f g : R⟦X⟧) :
    coeff (n + 1) (boxedSingletonSeries f g) =
      ∑ σ : {σ : NoncrossingPartition (univ : Finset (Fin (n + 1))) //
        ({0} : Finset (Fin (n + 1))) ∈ σ.val.parts},
        (∏ B ∈ σ.val.val.parts.erase {0}, coeff #B f) *
          ∏ E ∈ (kreweras σ.val).val.parts, coeff #E g := by
  rw [coeff_boxedSingletonSeries_succ]
  exact sum_subtype _ (fun π : NoncrossingPartition (univ : Finset (Fin (n + 1))) ↦
    by simp only [mem_filter, mem_univ, true_and]) _

private theorem coeff_boxedSingletonSeries_swap_eq (k : ℕ) (f g : R⟦X⟧) :
    coeff (k + 1) (boxedSingletonSeries g f) =
      ∑ τ : {τ : NoncrossingPartition (univ : Finset (Fin (k + 1))) // Fin.last k ∈ τ.val.part 0},
        (∏ B ∈ τ.val.val.parts, coeff #B f) *
          ∏ E ∈ (kreweras τ.val).val.parts.erase {Fin.last k}, coeff #E g := by
  rw [coeff_boxedSingletonSeries_succ_eq_sum_subtype]
  let e := Equiv.ofBijective kreweras (kreweras_bijective (s := (univ : Finset (Fin (k + 1)))))
  let esub : {σ : NoncrossingPartition (univ : Finset (Fin (k + 1))) //
      ({0} : Finset (Fin (k + 1))) ∈ σ.val.parts} ≃
      {τ : NoncrossingPartition (univ : Finset (Fin (k + 1))) // Fin.last k ∈ τ.val.part 0} :=
    e.subtypeEquiv singleton_zero_mem_parts_iff_last_mem_kreweras
  refine Fintype.sum_equiv esub _ _ fun σ ↦ ?_
  have he : (esub σ).val = kreweras σ.val := rfl
  rw [he, mul_comm]
  congr 1; have hrot : (finRotate (k + 1)).symm 0 = Fin.last k :=
    (finRotate (k + 1)).symm_apply_eq.2 finRotate_last.symm
  have himg : ({0} : Finset (Fin (k + 1))).map (finRotate (k + 1)).symm.toEmbedding =
      {Fin.last k} := by simp [hrot]
  rw [kreweras_kreweras, parts_rotate_symm, ← himg,
    ← image_erase (fun B E hBE ↦ Finset.map_injective _ hBE),
    prod_image fun B _ E _ hBE ↦ Finset.map_injective _ hBE]
  simp_rw [card_map]

private noncomputable def firstBoxedSum (F f g : R⟦X⟧) : ℕ → R
  | 0 => constantCoeff F
  | m + 1 =>
    ∑ π : NoncrossingPartition (univ : Finset (Fin (m + 1))),
      coeff #(π.val.part 0) F * (∏ B ∈ π.val.parts.erase (π.val.part 0), coeff #B f) *
        ∏ E ∈ (kreweras π).val.parts, coeff #E g

private theorem sum_last_mem_eq_firstBoxedSum_shift (F f g : R⟦X⟧) (k : ℕ) :
    (∑ τ : {τ : NoncrossingPartition (univ : Finset (Fin (k + 1))) // Fin.last k ∈ τ.val.part 0},
      coeff #(τ.val.val.part 0) F * (∏ B ∈ τ.val.val.parts.erase (τ.val.val.part 0), coeff #B f) *
        ∏ E ∈ (kreweras τ.val).val.parts.erase {Fin.last k}, coeff #E g) =
      firstBoxedSum (mk fun p ↦ coeff (p + 1) F) f g k := by
  rcases k with _ | a
  · have hbt : (⊥ : NoncrossingPartition (univ : Finset (Fin 1))) = ⊤ :=
      bot_eq_top_iff_card_le_one.2 (by simp)
    let τ_def : {τ : NoncrossingPartition (univ : Finset (Fin 1)) // Fin.last 0 ∈ τ.val.part 0} :=
      ⟨⊥, by simp⟩
    rw [Fintype.sum_eq_single τ_def
      (fun τ hτ ↦ absurd (Subtype.ext (le_bot_iff.1 (hbt ▸ le_top))) hτ),
      firstBoxedSum, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    change coeff #((⊥ : NoncrossingPartition (univ : Finset (Fin 1))).val.part 0) F *
      (∏ B ∈ (⊥ : NoncrossingPartition (univ : Finset (Fin 1))).val.parts.erase
        ((⊥ : NoncrossingPartition (univ : Finset (Fin 1))).val.part 0), coeff #B f) *
      (∏ E ∈ (kreweras (⊥ : NoncrossingPartition (univ : Finset (Fin 1)))).val.parts.erase
        {Fin.last 0}, coeff #E g) = coeff 1 F
    rw [kreweras_bot, ← hbt]; simp
  · symm; rw [firstBoxedSum]
    refine Fintype.sum_bijective adjoinLastNC (bijective_adjoinLastNC a) _ _ fun τ₀ ↦ ?_
    symm; have hcard0 : #((adjoinLastNC τ₀).val.val.part 0) = #(τ₀.val.part 0) + 1 := by
      change #((adjoinLast τ₀.val).part 0) = _
      rw [part_zero_adjoinLast, card_insert_of_notMem, card_map]
      intro h; obtain ⟨x, -, hx⟩ := mem_map.1 h; exact Fin.castSucc_ne_last x hx
    have hparts_erase : (adjoinLastNC τ₀).val.val.parts.erase ((adjoinLastNC τ₀).val.val.part 0) =
        (τ₀.val.parts.erase (τ₀.val.part 0)).image (Finset.map Fin.castSuccEmb) :=
      parts_adjoinLast_erase τ₀.val
    have hK_erase : (kreweras (adjoinLastNC τ₀).val).val.parts.erase {Fin.last (a + 1)} =
        (kreweras τ₀).val.parts.image (Finset.map Fin.castSuccEmb) := by
      change (kreweras ⟨adjoinLast τ₀.val,
        isNoncrossing_adjoinLast τ₀.property⟩).val.parts.erase _ =
        _
      rw [parts_kreweras_adjoinLast, erase_insert]
      rintro h; obtain ⟨B, _, hB⟩ := mem_image.1 h
      obtain ⟨x, -, hx⟩ := mem_map.1 (hB ▸ mem_singleton_self (Fin.last (a + 1)))
      exact Fin.castSucc_ne_last x hx
    rw [hcard0, coeff_mk, hparts_erase, hK_erase, prod_image_map_coeff, prod_image_map_coeff]

private theorem firstBoxedSum_succ (F f g : R⟦X⟧) (m : ℕ) :
    firstBoxedSum F f g (m + 1) =
      ∑ k ∈ range (m + 1),
        firstBoxedSum (mk fun p ↦ coeff (p + 1) F) f g k *
          coeff (m - k + 1) (boxedSingletonSeries f g) := by
  rw [firstBoxedSum]
  have hbij := (Fintype.sum_bijective (sigmaJuxtMax m) (bijective_sigmaJuxtMax m)
    (fun w ↦ coeff #((sigmaJuxtMax m w).val.part 0) F *
      (∏ B ∈ (sigmaJuxtMax m w).val.parts.erase ((sigmaJuxtMax m w).val.part 0), coeff #B f) *
      ∏ E ∈ (kreweras (sigmaJuxtMax m w)).val.parts, coeff #E g)
    (fun π ↦ coeff #(π.val.part 0) F * (∏ B ∈ π.val.parts.erase (π.val.part 0), coeff #B f) *
      ∏ E ∈ (kreweras π).val.parts, coeff #E g)
    fun _ ↦ rfl).symm
  rw [hbij, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ firstBoxedSum (mk fun p ↦ coeff (p + 1) F) f g k *
      coeff (m - k + 1) (boxedSingletonSeries f g))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type, coeff_boxedSingletonSeries_succ_eq_sum_subtype,
    ← sum_last_mem_eq_firstBoxedSum_shift F f g k.val, sum_mul_sum]
  refine sum_congr rfl fun τ _ ↦ sum_congr rfl fun σ _ ↦ ?_
  have hp0 : (sigmaJuxtMax m ⟨k, τ, σ⟩).val.part 0 = (τ.val.val.part 0).map (embL m k) :=
    part_zero_juxtMax k τ.val.val σ.val.val
  have hcard0 : #((sigmaJuxtMax m ⟨k, τ, σ⟩).val.part 0) = #(τ.val.val.part 0) := by
    rw [hp0, card_map]
  have hp_erase : (sigmaJuxtMax m ⟨k, τ, σ⟩).val.parts.erase ((sigmaJuxtMax m ⟨k, τ,
    σ⟩).val.part 0) =
      (τ.val.val.parts.erase (τ.val.val.part 0)).image (Finset.map (embL m k)) ∪
        (σ.val.val.parts.erase {0}).image (Finset.map (embR m k)) := by
    have hdisj := disjoint_juxtMax k τ.val.val σ.val.val σ.property
    have hnotMemR : (τ.val.val.part 0).map (embL m k) ∉
        (σ.val.val.parts.erase {0}).image (Finset.map (embR m k)) :=
      disjoint_left.1 hdisj (mem_image_of_mem _ (τ.val.val.part_mem.2 (mem_univ 0)))
    change (juxtMax k τ.val.val σ.val.val).parts.erase _ = _
    rw [hp0, parts_juxtMax k τ.val.val σ.property, erase_union_distrib, erase_eq_of_notMem hnotMemR,
      ← image_erase (f := Finset.map (embL m k)) (fun B E hBE ↦ Finset.map_injective _ hBE)]
  have hdisj_erase : Disjoint ((τ.val.val.parts.erase (τ.val.val.part 0)).image (Finset.map
    (embL m k)))
      ((σ.val.val.parts.erase {0}).image (Finset.map (embR m k))) :=
    (disjoint_juxtMax k τ.val.val σ.val.val σ.property).mono_left (image_subset_image
      (erase_subset _ _))
  have hK : (kreweras (sigmaJuxtMax m ⟨k, τ, σ⟩)).val.parts =
      ((kreweras τ.val).val.parts.erase {Fin.last k.val}).image (Finset.map (embL m k)) ∪
        (kreweras σ.val).val.parts.image (Finset.map (embR m k)) :=
    parts_kreweras_juxtMax k τ.val τ.property σ.val σ.property
  rw [hcard0, hp_erase, hK, prod_union hdisj_erase,
    prod_union (disjoint_kreweras_juxtMax k τ.val τ.property σ.val),
    prod_image_map_coeff, prod_image_map_coeff, prod_image_map_coeff, prod_image_map_coeff]
  ring

private theorem firstBoxedSum_eq_coeff_subst (f g : R⟦X⟧) (n : ℕ) (F : R⟦X⟧) :
    firstBoxedSum F f g n = coeff n (F.subst (boxedSingletonSeries f g)) := by
  set S : R⟦X⟧ := mk fun p ↦ coeff (p + 1) (boxedSingletonSeries f g)
  have hES : boxedSingletonSeries f g = X * S := by
    have h := eq_X_mul_shift_add_const (boxedSingletonSeries f g)
    rwa [constantCoeff_boxedSingletonSeries, map_zero, add_zero] at h
  induction n using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    rcases n with _ | m
    · rw [firstBoxedSum, coeff_zero_eq_constantCoeff_apply, constantCoeff_eq (F.subst _),
        constantCoeff_subst_of_constantCoeff_zero (S := R)
          (by rw [← constantCoeff_eq, constantCoeff_boxedSingletonSeries]) F,
        Algebra.algebraMap_self, RingHom.id_apply]
    · rw [firstBoxedSum_succ F f g m, hES, coeff_succ_subst_X_mul, mul_comm S, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ coeff i ((mk fun p ↦ coeff (p + 1) F).subst (X * S)) * coeff j S)]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [ih k (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))), hES,
        coeff_succ_X_mul, coeff_mk]

/-- Left singleton-root decomposition `f(E_{f, g}(X)) = f ⊠ g` for normalized formal power series
`f, g ∈ R⟦X⟧` (`constantCoeff f = 1`, `constantCoeff g = 1`). -/
theorem subst_boxedSingletonSeries_left {f g : R⟦X⟧} (hf0 : constantCoeff f = 1)
    (hg0 : constantCoeff g = 1) :
    f.subst (boxedSingletonSeries f g) = f.boxedConvolution g := by
  ext n; rw [← firstBoxedSum_eq_coeff_subst f g n f]
  rcases n with _ | m
  · simp [firstBoxedSum, hf0, hg0]
  · rw [firstBoxedSum, coeff_boxedConvolution (Nat.succ_ne_zero m)]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [← mul_prod_erase _ _ (π.val.part_mem.2 (mem_univ (0 : Fin (m + 1))))]

/-- Right singleton-root decomposition `g(E_{g, f}(X)) = f ⊠ g` for normalized formal power series
`f, g ∈ R⟦X⟧` (`constantCoeff f = 1`, `constantCoeff g = 1`). -/
theorem subst_boxedSingletonSeries_right {f g : R⟦X⟧} (hf0 : constantCoeff f = 1)
    (hg0 : constantCoeff g = 1) :
    g.subst (boxedSingletonSeries g f) = f.boxedConvolution g := by
  rw [boxedConvolution_comm, subst_boxedSingletonSeries_left hg0 hf0]

/-- Symmetric singleton-root product identity `E_{f, g}(X) * E_{g, f}(X) = X * (f ⊠ g - 1)` for
normalized formal power series `f, g ∈ R⟦X⟧` (`constantCoeff f = 1`, `constantCoeff g = 1`). -/
theorem boxedSingletonSeries_mul_symm {f g : R⟦X⟧} (hf0 : constantCoeff f = 1)
    (hg0 : constantCoeff g = 1) :
    boxedSingletonSeries f g * boxedSingletonSeries g f = X * (f.boxedConvolution g - 1) := by
  ext n
  rcases n with _ | _ | m
  · simp
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (boxedSingletonSeries f g) * coeff j (boxedSingletonSeries g f))]
    simp [sum_range_succ, hf0, hg0]
  · rw [coeff_succ_X_mul, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero,
      coeff_boxedConvolution (Nat.succ_ne_zero m), mul_comm (boxedSingletonSeries f g), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ coeff i (boxedSingletonSeries g f) * coeff j (boxedSingletonSeries f g)),
      sum_range_succ']
    have hz0 : coeff 0 (boxedSingletonSeries g f) = 0 := by simp
    have hz1 : coeff 0 (boxedSingletonSeries f g) = 0 := by simp
    rw [hz0, zero_mul, add_zero, sum_range_succ, Nat.sub_self, hz1, mul_zero, add_zero]
    have hbij := (Fintype.sum_bijective (sigmaJuxtMax m) (bijective_sigmaJuxtMax m)
      (fun w ↦ (∏ B ∈ (sigmaJuxtMax m w).val.parts, coeff #B f) *
        ∏ E ∈ (kreweras (sigmaJuxtMax m w)).val.parts, coeff #E g)
      (fun π ↦ (∏ B ∈ π.val.parts, coeff #B f) * ∏ E ∈ (kreweras π).val.parts, coeff #E g)
      fun _ ↦ rfl).symm
    have hsum_fin := Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ coeff (k + 1) (boxedSingletonSeries g f) *
        coeff (m + 1 + 1 - (k + 1)) (boxedSingletonSeries f g)) (m + 1)
    rw [hbij, Fintype.sum_sigma, ← hsum_fin]
    refine sum_congr rfl fun k _ ↦ ?_
    have hidx : m + 1 + 1 - (k.val + 1) = m - k.val + 1 := by omega
    rw [hidx, coeff_boxedSingletonSeries_swap_eq k.val f g,
      coeff_boxedSingletonSeries_succ_eq_sum_subtype (m - k.val) f g, sum_mul_sum,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun τ _ ↦ sum_congr rfl fun σ _ ↦ ?_
    have hp : (sigmaJuxtMax m ⟨k, τ, σ⟩).val.parts =
        τ.val.val.parts.image (Finset.map (embL m k)) ∪
          (σ.val.val.parts.erase {0}).image (Finset.map (embR m k)) :=
      parts_juxtMax k τ.val.val σ.property
    have hK : (kreweras (sigmaJuxtMax m ⟨k, τ, σ⟩)).val.parts =
        ((kreweras τ.val).val.parts.erase {Fin.last k.val}).image (Finset.map (embL m k)) ∪
          (kreweras σ.val).val.parts.image (Finset.map (embR m k)) :=
      parts_kreweras_juxtMax k τ.val τ.property σ.val σ.property
    rw [hp, hK, prod_union (disjoint_juxtMax k τ.val.val σ.val.val σ.property),
      prod_union (disjoint_kreweras_juxtMax k τ.val τ.property σ.val),
      prod_image_map_coeff, prod_image_map_coeff, prod_image_map_coeff, prod_image_map_coeff]
    ring

/-- Evaluating the singleton-root series at `f = 1 + X` yields `g - 1` whenever
`constantCoeff g = 1`. -/
theorem boxedSingletonSeries_one_add_X_left {g : R⟦X⟧} (hg0 : constantCoeff g = 1) :
    boxedSingletonSeries (1 + X) g = g - 1 := by
  have hE : HasSubst (boxedSingletonSeries (1 + X) g) := .of_constantCoeff_zero' (by simp)
  have hsub := subst_boxedSingletonSeries_left (f := (1 + X : R⟦X⟧)) (by simp) hg0
  rw [subst_add hE, subst_one, subst_X hE, one_add_X_boxedConvolution] at hsub
  exact eq_sub_of_add_eq' hsub

/-- The singleton-root series of `(1 + X, 1 + X)` is `X`. -/
@[simp] theorem boxedSingletonSeries_one_add_X :
    boxedSingletonSeries (1 + X : R⟦X⟧) (1 + X) = X := by
  rw [boxedSingletonSeries_one_add_X_left (by simp), add_sub_cancel_left]

end SingletonDecomposition

end PowerSeries
