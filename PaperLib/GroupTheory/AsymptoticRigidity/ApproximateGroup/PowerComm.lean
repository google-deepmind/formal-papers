module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.FiniteGleason
public import PaperLib.GroupTheory.AsymptoticRigidity.Nilprogression

/-!
# Universal Power-Commutator Decompositions in Nilpotent Groups

This module proves two pure-algebra universal `E`-th power decomposition identities in
`FreeGroup (Fin 2)` modulo `Group.lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 1)` — requiring
no Hall–Petrescu binomial formulas — together with their transfer to arbitrary step-`s`
nilpotent groups and quantitative Gleason-norm bounds for elements of `γ₂(FreeGroup (Fin 2))`:

* `Group.exists_commutator_pow_freeGroup` and `Group.exists_commutator_pow_eq_prod_pow`: for every
  step `s : ℕ` and `E ≥ 1`, there exist `M ≥ 1` (`E ∣ M`) and a fixed list `L` of words in
  `γ₂(FreeGroup (Fin 2))` such that in every step-`s` nilpotent group `G` and all `a, b : G`,
  `⁅a ^ M, b ^ M⁆ = (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod`.
* `Group.exists_mul_pow_freeGroup` and `Group.exists_mul_pow_eq_mul_prod_pow`: for every `s : ℕ`
  and `E ≥ 1`, there exist `N ≥ 1` (`E ∣ N`) and a fixed list `L` of words in
  `γ₂(FreeGroup (Fin 2))` such that in every step-`s` nilpotent group `G` and all `a, b : G`,
  `(a * b) ^ N = a ^ N * b ^ N * (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod`.
* `Group.exists_gleasonNorm_list_eval_comm_le` and
  `Group.exists_quotGleasonNorm_list_eval_comm_le`: every finite list of words in
  `γ₂(FreeGroup (Fin 2))` satisfies a uniform bilinear Gleason-norm bound
  `≤ C * cConj * cComm * ν a * ν b` on small elements `a, b`.
-/

@[expose] public section

open Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

/-! ### Elementary Group Identities for Powers and Commutators -/

section GroupIdentities

variable {G : Type*} [Group G]

private lemma list_prod_flatMap {α : Type*} (L : List α) (f : α → List G) :
    (L.flatMap f).prod = (L.map fun a ↦ (f a).prod).prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

private lemma comm_pow_left_eq_list_prod (a b : G) (k : ℕ) :
    ⁅a ^ k, b⁆ =
      ((List.range k).reverse.map fun j ↦ a ^ j * ⁅a, b⁆ * (a ^ j)⁻¹).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ← ih]
    simp only [pow_succ, commutatorElement_def]
    group

private lemma comm_pow_right_eq_list_prod (a b : G) (k : ℕ) :
    ⁅a, b ^ k⁆ = ((List.range k).map fun j ↦ b ^ j * ⁅a, b⁆ * (b ^ j)⁻¹).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← ih]
    simp only [pow_succ, commutatorElement_def]
    group

private lemma mul_pow_eq_pow_mul_conj_prod (g h : G) (k : ℕ) :
    (g * h) ^ k = g ^ k * ((List.range k).reverse.map fun j ↦ (g ^ j)⁻¹ * h * g ^ j).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, pow_succ', ih, pow_succ']
    group

private lemma pow_mul_eq_mul_pow_conj_comm (a b : G) (m : ℕ) :
    b ^ m * a = a * b ^ m *
      ((List.range m).reverse.map fun j ↦ (b ^ j)⁻¹ * ⁅b⁻¹, a⁻¹⁆ * b ^ j).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, pow_succ', mul_assoc, ih]
    simp only [commutatorElement_def]
    group

private lemma conj_list_prod (g : G) (L : List G) :
    g * L.prod * g⁻¹ = (L.map fun x ↦ g * x * g⁻¹).prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    group

private lemma exists_mul_pow_eq_pow_mul_pow_conj_comm (a b : G) (k : ℕ) :
    ∃ cs : List G,
      (a * b) ^ k = a ^ k * b ^ k * (cs.map fun c ↦ c * ⁅b⁻¹, a⁻¹⁆ * c⁻¹).prod := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨cs, hcs⟩ := ih
    let P : G := (cs.map fun c ↦ c * ⁅b⁻¹, a⁻¹⁆ * c⁻¹).prod
    let Q : G :=
      ((List.range k).reverse.map fun j ↦ (b ^ j)⁻¹ * ⁅b⁻¹, a⁻¹⁆ * b ^ j).prod
    let cs₁ : List G := (List.range k).reverse.map fun j ↦ b⁻¹ * (b ^ j)⁻¹
    let cs₂ : List G := cs.map fun c ↦ (a * b)⁻¹ * c
    refine ⟨cs₁ ++ cs₂, ?_⟩
    have h1 : b⁻¹ * Q * b = (cs₁.map fun c ↦ c * ⁅b⁻¹, a⁻¹⁆ * c⁻¹).prod := by
      have hconj := conj_list_prod b⁻¹
        ((List.range k).reverse.map fun j ↦ (b ^ j)⁻¹ * ⁅b⁻¹, a⁻¹⁆ * b ^ j)
      rw [inv_inv] at hconj
      change b⁻¹ * _ * b = _
      rw [hconj, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply]; group
    have h2 : (a * b)⁻¹ * P * (a * b) =
        (cs₂.map fun c ↦ c * ⁅b⁻¹, a⁻¹⁆ * c⁻¹).prod := by
      have hconj := conj_list_prod (a * b)⁻¹ (cs.map fun c ↦ c * ⁅b⁻¹, a⁻¹⁆ * c⁻¹)
      rw [inv_inv] at hconj
      change (a * b)⁻¹ * _ * (a * b) = _
      rw [hconj, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun c _ ↦ ?_
      simp only [Function.comp_apply]; group
    rw [List.map_append, List.prod_append, ← h1, ← h2]
    have hswap : b ^ k * a = a * b ^ k * Q := pow_mul_eq_mul_pow_conj_comm a b k
    have hcs' : (a * b) ^ k = a ^ k * b ^ k * P := hcs
    calc (a * b) ^ (k + 1)
        = (a * b) ^ k * (a * b) := pow_succ (a * b) k
      _ = (a ^ k * b ^ k * P) * (a * b) := by rw [hcs']
      _ = a ^ k * (b ^ k * a) * b * ((a * b)⁻¹ * P * (a * b)) := by group
      _ = a ^ k * (a * b ^ k * Q) * b * ((a * b)⁻¹ * P * (a * b)) := by rw [hswap]
      _ = a ^ (k + 1) * b ^ (k + 1) * (b⁻¹ * Q * b) * ((a * b)⁻¹ * P * (a * b)) := by
            rw [pow_succ, pow_succ]; group
      _ = _ := by group

private lemma list_prod_center_mul {z : G} (hz : z ∈ Subgroup.center G) (L : List G) :
    (L.map fun x ↦ z * x).prod = z ^ L.length * L.prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.prod_cons, pow_succ']
    have hcomm : hd * z ^ tl.length = z ^ tl.length * hd :=
      Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hz tl.length) hd
    calc z * hd * (z ^ tl.length * tl.prod)
        = z * (hd * z ^ tl.length) * tl.prod := by group
      _ = z * (z ^ tl.length * hd) * tl.prod := by rw [hcomm]
      _ = z * z ^ tl.length * (hd * tl.prod) := by group

private lemma mul_pow_of_mem_center {z u : G} (hz : z ∈ Subgroup.center G) (k : ℕ) :
    (z * u) ^ k = z ^ k * u ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    have hcomm : u ^ k * z = z * u ^ k := Subgroup.mem_center_iff.mp hz (u ^ k)
    calc z ^ k * u ^ k * (z * u)
        = z ^ k * (u ^ k * z) * u := by group
      _ = z ^ k * (z * u ^ k) * u := by rw [hcomm]
      _ = z ^ k * z * (u ^ k * u) := by group

end GroupIdentities

/-! ### Universal `E`-th Power Decompositions in `FreeGroup (Fin 2)` -/

section FreeGroupDecomp

private lemma mk_mem_center_of_mem_lcs (n : ℕ) (hn : 1 ≤ n) {z : FreeGroup (Fin 2)}
    (hz : z ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) n) :
    QuotientGroup.mk' (lowerCentralSeriesOne (FreeGroup (Fin 2)) (n + 1)) z ∈
      Subgroup.center
        (FreeGroup (Fin 2) ⧸ lowerCentralSeriesOne (FreeGroup (Fin 2)) (n + 1)) := by
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
  have hcomm : ⁅z, g⁆ ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) (n + 1) := by
    rw [lowerCentralSeriesOne_succ_eq_commutator _ hn]
    exact Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
  have h1 : QuotientGroup.mk' (lowerCentralSeriesOne (FreeGroup (Fin 2)) (n + 1)) ⁅z, g⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hcomm
  simp only [commutatorElement_def, map_mul, map_inv] at h1
  set pz := QuotientGroup.mk' (lowerCentralSeriesOne (FreeGroup (Fin 2)) (n + 1)) z
  set pg := QuotientGroup.mk' (lowerCentralSeriesOne (FreeGroup (Fin 2)) (n + 1)) g
  calc pg * pz = (pz * pg * pz⁻¹ * pg⁻¹)⁻¹ * (pz * pg) := by group
    _ = 1⁻¹ * (pz * pg) := by rw [h1]
    _ = pz * pg := by rw [inv_one, one_mul]

private lemma conj_pow_list_eq {G : Type*} [Group G] (g : G) (E : ℕ) (L : List G) :
    g * (L.map fun w ↦ w ^ E).prod * g⁻¹ =
      ((L.map fun w ↦ g * w * g⁻¹).map fun w ↦ w ^ E).prod := by
  rw [conj_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  simp only [Function.comp_apply, conj_pow]

/-- **Universal `E`-th Power Commutator Decomposition (Free-Group Form)**: for every `s : ℕ` and
`E ≥ 1`, there exist `M ≥ 1` divisible by `E` and a finite list `L` of elements of
`γ₂(FreeGroup (Fin 2))` such that `⁅x ^ M, y ^ M⁆ ≡ ∏_{w ∈ L} w ^ E (mod γ_{s+1})`. -/
theorem exists_commutator_pow_freeGroup (s E : ℕ) (hE : 1 ≤ E) :
    ∃ (M : ℕ) (L : List (FreeGroup (Fin 2))),
      1 ≤ M ∧ E ∣ M ∧
      (∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) ∧
      ⁅(FreeGroup.of (0 : Fin 2)) ^ M, (FreeGroup.of (1 : Fin 2)) ^ M⁆ *
        ((L.map fun w ↦ w ^ E).prod)⁻¹ ∈
        lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 1) := by
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  induction s with
  | zero =>
    refine ⟨E, [], hE, dvd_refl E, by simp, ?_⟩
    exact mem_lowerCentralSeriesOne_one _
  | succ s ih =>
    rcases s with _ | s
    · refine ⟨E, [], hE, dvd_refl E, by simp, ?_⟩
      simp only [List.map_nil, List.prod_nil, inv_one, mul_one]
      rw [lowerCentralSeriesOne_two_eq_commutator]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · obtain ⟨M₁, L₁, hM₁_pos, hE_M₁, hL₁_mem, hmod₁⟩ := ih
      let W₁ : FreeGroup (Fin 2) := (L₁.map fun w ↦ w ^ E).prod
      let z : FreeGroup (Fin 2) := ⁅x ^ M₁, y ^ M₁⁆ * W₁⁻¹
      have hz_lcs : z ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 2) := hmod₁
      have hz_lcs2 : z ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 :=
        lowerCentralSeriesOne_antitone _ (by omega : 2 ≤ s + 2) hz_lcs
      let N : Subgroup (FreeGroup (Fin 2)) :=
        lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 3)
      let π : FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⧸ N := QuotientGroup.mk' N
      have hz_cent : π z ∈ Subgroup.center (FreeGroup (Fin 2) ⧸ N) :=
        mk_mem_center_of_mem_lcs (s + 2) (by omega) hz_lcs
      have hcomm_eq : ⁅x ^ M₁, y ^ M₁⁆ = z * W₁ := by
        dsimp only [z]; group
      -- Step 1: raise the left factor `x ^ M₁` to the `E`-th power.
      let L₂ : List (FreeGroup (Fin 2)) :=
        z :: ((List.range E).reverse.flatMap fun j ↦
          L₁.map fun w ↦ (x ^ M₁) ^ j * w * ((x ^ M₁) ^ j)⁻¹)
      have hL₂_mem : ∀ w ∈ L₂, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hz_lcs2
        · rcases List.mem_flatMap.mp hw' with ⟨j, -, hwj⟩
          rcases List.mem_map.mp hwj with ⟨u, hu, rfl⟩
          exact (instNormalLowerCentralSeriesOne _ 2).conj_mem u (hL₁_mem u hu) _
      have hstep1 : π ⁅(x ^ M₁) ^ E, y ^ M₁⁆ = π ((L₂.map fun w ↦ w ^ E).prod) := by
        rw [map_commutatorElement, map_pow, comm_pow_left_eq_list_prod]
        let f : ℕ → FreeGroup (Fin 2) ⧸ N := fun j ↦
          π ((((L₁.map fun w ↦ (x ^ M₁) ^ j * w * ((x ^ M₁) ^ j)⁻¹).map
            fun w ↦ w ^ E).prod))
        have hitem : ∀ j : ℕ,
            π (x ^ M₁) ^ j * ⁅π (x ^ M₁), π (y ^ M₁)⁆ * (π (x ^ M₁) ^ j)⁻¹ =
              π z * f j := fun j ↦ by
          rw [← map_commutatorElement, hcomm_eq, map_mul]
          have hcz : π (x ^ M₁) ^ j * π z * (π (x ^ M₁) ^ j)⁻¹ = π z := by
            have := Subgroup.mem_center_iff.mp hz_cent (π (x ^ M₁) ^ j)
            rw [this]; group
          have hconj_π : π (x ^ M₁) ^ j * π W₁ * (π (x ^ M₁) ^ j)⁻¹ =
              π ((x ^ M₁) ^ j * W₁ * ((x ^ M₁) ^ j)⁻¹) := by
            simp only [map_mul, map_inv, map_pow]
          calc π (x ^ M₁) ^ j * (π z * π W₁) * (π (x ^ M₁) ^ j)⁻¹
              = (π (x ^ M₁) ^ j * π z * (π (x ^ M₁) ^ j)⁻¹) *
                  (π (x ^ M₁) ^ j * π W₁ * (π (x ^ M₁) ^ j)⁻¹) := by group
            _ = π z * π ((x ^ M₁) ^ j * W₁ * ((x ^ M₁) ^ j)⁻¹) := by rw [hcz, hconj_π]
            _ = π z * f j := by dsimp only [f, W₁]; rw [conj_pow_list_eq]
        have hmap_eq : ((List.range E).reverse.map fun j ↦
              π (x ^ M₁) ^ j * ⁅π (x ^ M₁), π (y ^ M₁)⁆ * (π (x ^ M₁) ^ j)⁻¹) =
            ((List.range E).reverse.map f).map fun u ↦ π z * u := by
          rw [List.map_map]
          exact List.map_congr_left fun j _ ↦ hitem j
        rw [hmap_eq, list_prod_center_mul hz_cent, List.length_map, List.length_reverse,
          List.length_range]
        dsimp only [L₂]
        conv_rhs => rw [List.map_cons, List.prod_cons, map_mul, map_pow]
        congr 1
        rw [List.map_flatMap, list_prod_flatMap, map_list_prod, List.map_map]
        rfl
      -- Step 2: raise the right factor `y ^ M₁` to the `E`-th power.
      let L : List (FreeGroup (Fin 2)) :=
        (List.range E).flatMap fun j ↦
          L₂.map fun w ↦ (y ^ M₁) ^ j * w * ((y ^ M₁) ^ j)⁻¹
      have hL_mem : ∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 := by
        intro w hw
        rcases List.mem_flatMap.mp hw with ⟨j, -, hwj⟩
        rcases List.mem_map.mp hwj with ⟨u, hu, rfl⟩
        exact (instNormalLowerCentralSeriesOne _ 2).conj_mem u (hL₂_mem u hu) _
      refine ⟨M₁ * E, L, Nat.mul_pos hM₁_pos hE, dvd_mul_of_dvd_right (dvd_refl E) M₁,
        hL_mem, ?_⟩
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change π (⁅x ^ (M₁ * E), y ^ (M₁ * E)⁆ * ((L.map fun w ↦ w ^ E).prod)⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one, pow_mul, pow_mul, map_commutatorElement,
        map_pow π (y ^ M₁) E, comm_pow_right_eq_list_prod]
      have hitem2 : ∀ j : ℕ,
          π (y ^ M₁) ^ j * ⁅π ((x ^ M₁) ^ E), π (y ^ M₁)⁆ * (π (y ^ M₁) ^ j)⁻¹ =
            π ((((L₂.map fun w ↦ (y ^ M₁) ^ j * w * ((y ^ M₁) ^ j)⁻¹).map
              fun w ↦ w ^ E).prod)) := fun j ↦ by
        rw [← map_commutatorElement, hstep1, ← map_pow, ← map_inv, ← map_mul, ← map_mul,
          conj_pow_list_eq]
      rw [List.map_congr_left fun j _ ↦ hitem2 j]
      dsimp only [L]
      rw [List.map_flatMap, list_prod_flatMap, map_list_prod, List.map_map]
      rfl

private theorem freeGroup_lift_eq_of_mul_inv_mem {G : Type*} [Group G] {s : ℕ}
    (hnil : IsNilpotentOfStep G s) (a b : G) {x y : FreeGroup (Fin 2)}
    (hmod : x * y⁻¹ ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 1)) :
    FreeGroup.lift ![a, b] x = FreeGroup.lift ![a, b] y := by
  let φ : FreeGroup (Fin 2) →* G := FreeGroup.lift ![a, b]
  have hmem : φ (x * y⁻¹) ∈ lowerCentralSeriesOne G (s + 1) :=
    map_lowerCentralSeriesOne_le φ (s + 1) ⟨_, hmod, rfl⟩
  rw [isNilpotentOfStep_iff.mp hnil, Subgroup.mem_bot, map_mul, map_inv, mul_inv_eq_one] at hmem
  exact hmem

private theorem freeGroup_lift_prod_pow {G : Type*} [Group G] (a b : G)
    (L : List (FreeGroup (Fin 2))) (E : ℕ) :
    FreeGroup.lift ![a, b] (L.map fun w ↦ w ^ E).prod =
      (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod := by
  rw [map_list_prod, List.map_map]
  congr 1; ext w; simp [map_pow]

/-- **Universal `E`-th Power Commutator Decomposition**: for every `s : ℕ` and `E ≥ 1`, there
exist `M ≥ 1` (`E ∣ M`) and a fixed list `L` of words in `γ₂(FreeGroup (Fin 2))` such that in
EVERY step-`s` nilpotent group `G` and all `a, b : G`,
`⁅a ^ M, b ^ M⁆ = (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod`. -/
theorem exists_commutator_pow_eq_prod_pow (s E : ℕ) (hE : 1 ≤ E) :
    ∃ (M : ℕ) (L : List (FreeGroup (Fin 2))),
      1 ≤ M ∧ E ∣ M ∧
      (∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) ∧
      ∀ (G : Type*) [Group G], IsNilpotentOfStep G s →
        ∀ a b : G,
          ⁅a ^ M, b ^ M⁆ = (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod := by
  obtain ⟨M, L, hM, hEM, hL, hmod⟩ := exists_commutator_pow_freeGroup s E hE
  refine ⟨M, L, hM, hEM, hL, fun G _ hnil a b ↦ ?_⟩
  have h1 := freeGroup_lift_eq_of_mul_inv_mem hnil a b hmod
  rw [map_commutatorElement, map_pow, map_pow, freeGroup_lift_prod_pow] at h1
  simpa using h1

/-- **Left-Power Commutator Decomposition (Free-Group Form)**: for every `s : ℕ` and `E ≥ 1`,
there exist `M ≥ 1` (`E ∣ M`) and a finite list `L` of words in `γ₂(FreeGroup (Fin 2))` such that
`⁅x ^ M, y⁆ ≡ ∏_{w ∈ L} w ^ E (mod γ_{s+1})` — raising ONLY the left factor `x` to `M`. -/
theorem exists_commutator_pow_left_freeGroup (s E : ℕ) (hE : 1 ≤ E) :
    ∃ (M : ℕ) (L : List (FreeGroup (Fin 2))),
      1 ≤ M ∧ E ∣ M ∧
      (∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) ∧
      ⁅(FreeGroup.of (0 : Fin 2)) ^ M, FreeGroup.of (1 : Fin 2)⁆ *
        ((L.map fun w ↦ w ^ E).prod)⁻¹ ∈
        lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 1) := by
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  induction s with
  | zero =>
    refine ⟨E, [], hE, dvd_refl E, by simp, ?_⟩
    exact mem_lowerCentralSeriesOne_one _
  | succ s ih =>
    rcases s with _ | s
    · refine ⟨E, [], hE, dvd_refl E, by simp, ?_⟩
      simp only [List.map_nil, List.prod_nil, inv_one, mul_one]
      rw [lowerCentralSeriesOne_two_eq_commutator]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · obtain ⟨M₁, L₁, hM₁_pos, -, hL₁_mem, hmod₁⟩ := ih
      let W₁ : FreeGroup (Fin 2) := (L₁.map fun w ↦ w ^ E).prod
      let z : FreeGroup (Fin 2) := ⁅x ^ M₁, y⁆ * W₁⁻¹
      have hz_lcs : z ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 2) := hmod₁
      have hz_lcs2 : z ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 :=
        lowerCentralSeriesOne_antitone _ (by omega : 2 ≤ s + 2) hz_lcs
      let N : Subgroup (FreeGroup (Fin 2)) :=
        lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 3)
      let π : FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⧸ N := QuotientGroup.mk' N
      have hz_cent : π z ∈ Subgroup.center (FreeGroup (Fin 2) ⧸ N) :=
        mk_mem_center_of_mem_lcs (s + 2) (by omega) hz_lcs
      have hcomm_eq : ⁅x ^ M₁, y⁆ = z * W₁ := by
        dsimp only [z]; group
      let L₂ : List (FreeGroup (Fin 2)) :=
        z :: ((List.range E).reverse.flatMap fun j ↦
          L₁.map fun w ↦ (x ^ M₁) ^ j * w * ((x ^ M₁) ^ j)⁻¹)
      have hL₂_mem : ∀ w ∈ L₂, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hz_lcs2
        · rcases List.mem_flatMap.mp hw' with ⟨j, -, hwj⟩
          rcases List.mem_map.mp hwj with ⟨u, hu, rfl⟩
          exact (instNormalLowerCentralSeriesOne _ 2).conj_mem u (hL₁_mem u hu) _
      refine ⟨M₁ * E, L₂, Nat.mul_pos hM₁_pos hE, dvd_mul_of_dvd_right (dvd_refl E) M₁,
        hL₂_mem, ?_⟩
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change π (⁅x ^ (M₁ * E), y⁆ * ((L₂.map fun w ↦ w ^ E).prod)⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one, pow_mul, map_commutatorElement, map_pow,
        comm_pow_left_eq_list_prod]
      let f : ℕ → FreeGroup (Fin 2) ⧸ N := fun j ↦
        π ((((L₁.map fun w ↦ (x ^ M₁) ^ j * w * ((x ^ M₁) ^ j)⁻¹).map
          fun w ↦ w ^ E).prod))
      have hitem : ∀ j : ℕ,
          π (x ^ M₁) ^ j * ⁅π (x ^ M₁), π y⁆ * (π (x ^ M₁) ^ j)⁻¹ =
            π z * f j := fun j ↦ by
        rw [← map_commutatorElement, hcomm_eq, map_mul]
        have hcz : π (x ^ M₁) ^ j * π z * (π (x ^ M₁) ^ j)⁻¹ = π z := by
          have := Subgroup.mem_center_iff.mp hz_cent (π (x ^ M₁) ^ j)
          rw [this]; group
        have hconj_π : π (x ^ M₁) ^ j * π W₁ * (π (x ^ M₁) ^ j)⁻¹ =
            π ((x ^ M₁) ^ j * W₁ * ((x ^ M₁) ^ j)⁻¹) := by
          simp only [map_mul, map_inv, map_pow]
        calc π (x ^ M₁) ^ j * (π z * π W₁) * (π (x ^ M₁) ^ j)⁻¹
            = (π (x ^ M₁) ^ j * π z * (π (x ^ M₁) ^ j)⁻¹) *
                (π (x ^ M₁) ^ j * π W₁ * (π (x ^ M₁) ^ j)⁻¹) := by group
          _ = π z * π ((x ^ M₁) ^ j * W₁ * ((x ^ M₁) ^ j)⁻¹) := by rw [hcz, hconj_π]
          _ = π z * f j := by dsimp only [f, W₁]; rw [conj_pow_list_eq]
      have hmap_eq : ((List.range E).reverse.map fun j ↦
            π (x ^ M₁) ^ j * ⁅π (x ^ M₁), π y⁆ * (π (x ^ M₁) ^ j)⁻¹) =
          ((List.range E).reverse.map f).map fun u ↦ π z * u := by
        rw [List.map_map]
        exact List.map_congr_left fun j _ ↦ hitem j
      rw [hmap_eq, list_prod_center_mul hz_cent, List.length_map, List.length_reverse,
        List.length_range]
      dsimp only [L₂]
      conv_rhs => rw [List.map_cons, List.prod_cons, map_mul, map_pow]
      congr 1
      rw [List.map_flatMap, list_prod_flatMap, map_list_prod, List.map_map]
      rfl

/-- **Universal Left-Power Commutator Decomposition**: for every `s : ℕ` and `E ≥ 1`, there
exist `M ≥ 1` (`E ∣ M`) and a fixed list `L` of words in `γ₂(FreeGroup (Fin 2))` such that in
EVERY step-`s` nilpotent group `G` and all `a, b : G`,
`⁅a ^ M, b⁆ = (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod`. -/
theorem exists_commutator_pow_left_eq_prod_pow (s E : ℕ) (hE : 1 ≤ E) :
    ∃ (M : ℕ) (L : List (FreeGroup (Fin 2))),
      1 ≤ M ∧ E ∣ M ∧
      (∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) ∧
      ∀ (G : Type*) [Group G], IsNilpotentOfStep G s →
        ∀ a b : G,
          ⁅a ^ M, b⁆ = (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod := by
  obtain ⟨M, L, hM, hEM, hL, hmod⟩ := exists_commutator_pow_left_freeGroup s E hE
  refine ⟨M, L, hM, hEM, hL, fun G _ hnil a b ↦ ?_⟩
  have h1 := freeGroup_lift_eq_of_mul_inv_mem hnil a b hmod
  rw [map_commutatorElement, map_pow, freeGroup_lift_prod_pow] at h1
  simpa using h1

/-- **Universal `E`-th Power Product-Power Decomposition (Free-Group Form)**: for every `s : ℕ`
and `E ≥ 1`, there exist `N ≥ 1` divisible by `E` and a finite list `L` of elements of
`γ₂(FreeGroup (Fin 2))` such that
`(x * y) ^ N ≡ x ^ N * y ^ N * ∏_{w ∈ L} w ^ E (mod γ_{s+1})`. -/
theorem exists_mul_pow_freeGroup (s E : ℕ) (hE : 1 ≤ E) :
    ∃ (N : ℕ) (L : List (FreeGroup (Fin 2))),
      1 ≤ N ∧ E ∣ N ∧
      (∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) ∧
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) ^ N *
        (FreeGroup.of (0 : Fin 2) ^ N * FreeGroup.of (1 : Fin 2) ^ N *
          (L.map fun w ↦ w ^ E).prod)⁻¹ ∈
        lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 1) := by
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  induction s generalizing E with
  | zero =>
    refine ⟨E, [], hE, dvd_refl E, by simp, ?_⟩
    exact mem_lowerCentralSeriesOne_one _
  | succ s ih =>
    rcases s with _ | s
    · refine ⟨E, [], hE, dvd_refl E, by simp, ?_⟩
      simp only [List.map_nil, List.prod_nil, mul_one]
      let K : Subgroup (FreeGroup (Fin 2)) := lowerCentralSeriesOne (FreeGroup (Fin 2)) 2
      let π : FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⧸ K := QuotientGroup.mk' K
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change π ((x * y) ^ E * (x ^ E * y ^ E)⁻¹) = 1
      have hcomm : Commute (π x) (π y) := by
        have hmem : ⁅x, y⁆ ∈ K := by
          rw [show K = _root_.commutator (FreeGroup (Fin 2)) from
            lowerCentralSeriesOne_two_eq_commutator _]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
        have h1 : π ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
        simp only [commutatorElement_def, map_mul, map_inv] at h1
        change π x * π y = π y * π x
        calc π x * π y = (π x * π y * (π x)⁻¹ * (π y)⁻¹) * (π y * π x) := by group
          _ = 1 * (π y * π x) := by rw [h1]
          _ = π y * π x := one_mul _
      rw [map_mul, map_inv, mul_inv_eq_one, map_pow, map_mul, map_mul, map_pow, map_pow]
      exact hcomm.mul_pow E
    · obtain ⟨M₁, L_A, hM₁_pos, -, hLA_mem, hLA_mod⟩ :=
        exists_commutator_pow_freeGroup (s + 2) E hE
      have hEM₁_pos : 1 ≤ E * M₁ := Nat.mul_pos hE hM₁_pos
      obtain ⟨N₁, L₁, hN₁_pos, hEM₁_dvd, hL₁_mem, hmod₁⟩ := ih (E * M₁) hEM₁_pos
      obtain ⟨q, hN₁_eq⟩ := hEM₁_dvd
      have hN₁_M₁ : N₁ = (E * q) * M₁ := by rw [hN₁_eq]; ring
      let W₁ : FreeGroup (Fin 2) := (L₁.map fun w ↦ w ^ (E * M₁)).prod
      let z : FreeGroup (Fin 2) := (x * y) ^ N₁ * (x ^ N₁ * y ^ N₁ * W₁)⁻¹
      have hz_lcs : z ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 2) := hmod₁
      have hz_lcs2 : z ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 :=
        lowerCentralSeriesOne_antitone _ (by omega : 2 ≤ s + 2) hz_lcs
      let Nsub : Subgroup (FreeGroup (Fin 2)) :=
        lowerCentralSeriesOne (FreeGroup (Fin 2)) (s + 3)
      let π : FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⧸ Nsub := QuotientGroup.mk' Nsub
      have hz_cent : π z ∈ Subgroup.center (FreeGroup (Fin 2) ⧸ Nsub) :=
        mk_mem_center_of_mem_lcs (s + 2) (by omega) hz_lcs
      let A : FreeGroup (Fin 2) := x ^ N₁
      let B : FreeGroup (Fin 2) := y ^ N₁
      -- Express `⁅B⁻¹, A⁻¹⁆` as a product of `E`-th powers mod `Nsub` via `L_A`.
      let φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
        FreeGroup.lift ![(y ^ (E * q))⁻¹, (x ^ (E * q))⁻¹]
      have hφ_x : φ x = (y ^ (E * q))⁻¹ := by simp [φ, x]
      have hφ_y : φ y = (x ^ (E * q))⁻¹ := by simp [φ, y]
      have hφ_comm : π ⁅B⁻¹, A⁻¹⁆ = π (((L_A.map φ).map fun w ↦ w ^ E).prod) := by
        have hmem :
            φ (⁅x ^ M₁, y ^ M₁⁆ * ((L_A.map fun w ↦ w ^ E).prod)⁻¹) ∈ Nsub :=
          map_lowerCentralSeriesOne_le φ (s + 3) ⟨_, hLA_mod, rfl⟩
        have h1 : π (φ (⁅x ^ M₁, y ^ M₁⁆ * ((L_A.map fun w ↦ w ^ E).prod)⁻¹)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hmem
        rw [map_mul, map_inv, map_commutatorElement, map_pow, map_pow, hφ_x, hφ_y,
          inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← hN₁_M₁, map_mul, map_inv,
          mul_inv_eq_one, map_list_prod, List.map_map] at h1
        have h2 : (List.map (φ ∘ fun w ↦ w ^ E) L_A).prod =
            ((L_A.map φ).map fun w ↦ w ^ E).prod := by
          rw [List.map_map]
          congr 1; refine List.map_congr_left fun w _ ↦ ?_
          simp only [Function.comp_apply, map_pow]
        rwa [h2] at h1
      have hφLA_mem : ∀ w ∈ L_A.map φ, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        exact map_lowerCentralSeriesOne_le φ 2 ⟨u, hLA_mem u hu, rfl⟩
      -- Bubble-sort `(A * B) ^ E` into `A ^ E * B ^ E` times conjugates of `⁅B⁻¹, A⁻¹⁆`.
      obtain ⟨cs, hcs⟩ := exists_mul_pow_eq_pow_mul_pow_conj_comm A B E
      let L_ab : List (FreeGroup (Fin 2)) :=
        cs.flatMap fun c ↦ (L_A.map φ).map fun w ↦ c * w * c⁻¹
      have hLab_mem : ∀ w ∈ L_ab, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 := by
        intro w hw
        rcases List.mem_flatMap.mp hw with ⟨c, -, hwc⟩
        rcases List.mem_map.mp hwc with ⟨u, hu, rfl⟩
        exact (instNormalLowerCentralSeriesOne _ 2).conj_mem u (hφLA_mem u hu) c
      have hAB_pow : π ((A * B) ^ E) =
          π (A ^ E * B ^ E) * π ((L_ab.map fun w ↦ w ^ E).prod) := by
        rw [hcs, map_mul, map_list_prod, List.map_map]
        congr 1
        dsimp only [L_ab]
        rw [List.map_flatMap, list_prod_flatMap, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun c _ ↦ ?_
        simp only [Function.comp_apply, map_mul, map_inv]
        rw [hφ_comm, ← map_inv, ← map_mul, ← map_mul, conj_pow_list_eq]
      -- Push `W₁` to the right in `((A * B) * W₁) ^ E`.
      let L₁M : List (FreeGroup (Fin 2)) := L₁.map fun w ↦ w ^ M₁
      have hW₁_eq : W₁ = (L₁M.map fun w ↦ w ^ E).prod := by
        dsimp only [W₁, L₁M]
        rw [List.map_map]
        congr 1; refine List.map_congr_left fun w _ ↦ ?_
        simp only [Function.comp_apply, mul_comm E M₁, pow_mul]
      have hL₁M_mem : ∀ w ∈ L₁M, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        exact (lowerCentralSeriesOne (FreeGroup (Fin 2)) 2).pow_mem (hL₁_mem u hu) M₁
      let L_w : List (FreeGroup (Fin 2)) :=
        (List.range E).reverse.flatMap fun j ↦
          L₁M.map fun w ↦ ((A * B) ^ j)⁻¹ * w * (A * B) ^ j
      have hLw_mem : ∀ w ∈ L_w, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 := by
        intro w hw
        rcases List.mem_flatMap.mp hw with ⟨j, -, hwj⟩
        rcases List.mem_map.mp hwj with ⟨u, hu, rfl⟩
        have hconj := (instNormalLowerCentralSeriesOne _ 2).conj_mem u (hL₁M_mem u hu)
          ((A * B) ^ j)⁻¹
        simpa [inv_inv] using hconj
      have hW_push : π (((A * B) * W₁) ^ E) =
          π ((A * B) ^ E) * π ((L_w.map fun w ↦ w ^ E).prod) := by
        rw [mul_pow_eq_pow_mul_conj_prod, map_mul, map_list_prod, List.map_map]
        congr 1
        dsimp only [L_w]
        rw [List.map_flatMap, list_prod_flatMap, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        simp only [Function.comp_apply]
        have hconj := conj_pow_list_eq ((A * B) ^ j)⁻¹ E L₁M
        rw [inv_inv, ← hW₁_eq] at hconj
        rw [hconj]
      -- Combine `(A * B * W₁) ^ E` with central `z ^ E`.
      let L : List (FreeGroup (Fin 2)) := L_ab ++ L_w ++ [z]
      have hL_mem : ∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 := by
        intro w hw
        rcases List.mem_append.mp hw with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hLab_mem w h1
          · exact hLw_mem w h2
        · rw [List.mem_singleton.mp h3]; exact hz_lcs2
      refine ⟨N₁ * E, L, Nat.mul_pos hN₁_pos hE,
        dvd_mul_of_dvd_right (dvd_refl E) N₁, hL_mem, ?_⟩
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change π ((x * y) ^ (N₁ * E) *
        (x ^ (N₁ * E) * y ^ (N₁ * E) * (L.map fun w ↦ w ^ E).prod)⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
      have hxy : (x * y) ^ N₁ = z * ((A * B) * W₁) := by dsimp only [z, A, B]; group
      have hLHS : π ((x * y) ^ (N₁ * E)) =
          π z ^ E * (π (A ^ E * B ^ E) * π ((L_ab.map fun w ↦ w ^ E).prod) *
            π ((L_w.map fun w ↦ w ^ E).prod)) := by
        rw [pow_mul, hxy, map_pow, map_mul, mul_pow_of_mem_center hz_cent E,
          ← map_pow π (A * B * W₁) E, hW_push, hAB_pow, mul_assoc]
      have hRHS : π (x ^ (N₁ * E) * y ^ (N₁ * E) * (L.map fun w ↦ w ^ E).prod) =
          π (A ^ E * B ^ E) * π ((L_ab.map fun w ↦ w ^ E).prod) *
            π ((L_w.map fun w ↦ w ^ E).prod) * π z ^ E := by
        dsimp only [L, A, B]
        rw [pow_mul, pow_mul, List.map_append, List.map_append, List.map_singleton,
          List.prod_append, List.prod_append, List.prod_singleton]
        simp only [map_mul, map_pow]
        group
      rw [hLHS, hRHS]
      exact (Subgroup.mem_center_iff.mp ((Subgroup.center _).pow_mem hz_cent E) _).symm

/-- **Universal `E`-th Power Product-Power Decomposition**: for every `s : ℕ` and `E ≥ 1`, there
exist `N ≥ 1` (`E ∣ N`) and a fixed list `L` of words in `γ₂(FreeGroup (Fin 2))` such that in
EVERY step-`s` nilpotent group `G` and all `a, b : G`,
`(a * b) ^ N = a ^ N * b ^ N * (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod`. -/
theorem exists_mul_pow_eq_mul_prod_pow (s E : ℕ) (hE : 1 ≤ E) :
    ∃ (N : ℕ) (L : List (FreeGroup (Fin 2))),
      1 ≤ N ∧ E ∣ N ∧
      (∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) ∧
      ∀ (G : Type*) [Group G], IsNilpotentOfStep G s →
        ∀ a b : G,
          (a * b) ^ N = a ^ N * b ^ N * (L.map fun w ↦ (FreeGroup.lift ![a, b] w) ^ E).prod := by
  obtain ⟨N, L, hN, hEN, hL, hmod⟩ := exists_mul_pow_freeGroup s E hE
  refine ⟨N, L, hN, hEN, hL, fun G _ hnil a b ↦ ?_⟩
  have h1 := freeGroup_lift_eq_of_mul_inv_mem hnil a b hmod
  rw [map_pow, map_mul, map_mul, map_mul, map_pow, map_pow, freeGroup_lift_prod_pow] at h1
  simpa using h1

end FreeGroupDecomp

/-! ### Normal-Closure Decomposition and Gleason-Norm Bounds for `γ₂(FreeGroup (Fin 2))` -/

section CommutatorGleasonBounds

private lemma freeGroup_fin2_comm_normalClosure_eq_lcs_two :
    lowerCentralSeriesOne (FreeGroup (Fin 2)) 2 ≤
      Subgroup.normalClosure ({⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆} :
        Set (FreeGroup (Fin 2))) := by
  let K : Subgroup (FreeGroup (Fin 2)) :=
    Subgroup.normalClosure {⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆}
  let π : FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⧸ K := QuotientGroup.mk' K
  have hcomm01 : Commute (π (FreeGroup.of 0)) (π (FreeGroup.of 1)) := by
    have hmem : ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ ∈ K :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    have h1 : π ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    change π (FreeGroup.of 0) * π (FreeGroup.of 1) = π (FreeGroup.of 1) * π (FreeGroup.of 0)
    calc π (FreeGroup.of 0) * π (FreeGroup.of 1)
        = (π (FreeGroup.of 0) * π (FreeGroup.of 1) * (π (FreeGroup.of 0))⁻¹ *
            (π (FreeGroup.of 1))⁻¹) * (π (FreeGroup.of 1) * π (FreeGroup.of 0)) := by group
      _ = 1 * (π (FreeGroup.of 1) * π (FreeGroup.of 0)) := by rw [h1]
      _ = π (FreeGroup.of 1) * π (FreeGroup.of 0) := one_mul _
  have hcomm_gen : ∀ (i : Fin 2) (g : FreeGroup (Fin 2)),
      Commute (π g) (π (FreeGroup.of i)) := fun i g ↦ by
    refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
    · rw [map_one]; exact Commute.one_left _
    · intro j
      fin_cases i <;> fin_cases j
      · exact Commute.refl _
      · exact hcomm01.symm
      · exact hcomm01
      · exact Commute.refl _
    · intro j _
      rw [map_inv]
      refine Commute.inv_left ?_
      fin_cases i <;> fin_cases j
      · exact Commute.refl _
      · exact hcomm01.symm
      · exact hcomm01
      · exact Commute.refl _
    · intro a b ha hb
      rw [map_mul]
      exact ha.mul_left hb
  have hcomm_all : ∀ g h : FreeGroup (Fin 2), Commute (π g) (π h) := fun g h ↦ by
    refine FreeGroup.induction_on h ?_ ?_ ?_ ?_
    · rw [map_one]; exact Commute.one_right _
    · intro i; exact hcomm_gen i g
    · intro i _; rw [map_inv]; exact (hcomm_gen i g).inv_right
    · intro a b ha hb; rw [map_mul]; exact ha.mul_right hb
  rw [lowerCentralSeriesOne_two_eq_commutator, _root_.commutator_def, Subgroup.commutator_le]
  intro a _ b _
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change π ⁅a, b⁆ = 1
  rw [map_commutatorElement, commutatorElement_def, (hcomm_all a b).eq]
  group

/-- Every element of `γ₂(FreeGroup (Fin 2))` is a finite product of conjugates of
`⁅of 0, of 1⁆^{±1}`. -/
theorem exists_conj_comm_decomp_of_mem_lcs_two {w : FreeGroup (Fin 2)}
    (hw : w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) :
    ∃ L : List (FreeGroup (Fin 2) × Bool),
      w = (L.map fun p ↦
        p.1 * signedGen ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ p.2 *
          p.1⁻¹).prod := by
  let c : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
  let S : Subgroup (FreeGroup (Fin 2)) :=
    { carrier := {g | ∃ L : List (FreeGroup (Fin 2) × Bool),
        g = (L.map fun p ↦ p.1 * signedGen c p.2 * p.1⁻¹).prod}
      one_mem' := ⟨[], by simp⟩
      mul_mem' := by
        rintro _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
        exact ⟨L₁ ++ L₂, by rw [List.map_append, List.prod_append]⟩
      inv_mem' := by
        rintro _ ⟨L, rfl⟩
        refine ⟨(L.map fun p ↦ (p.1, !p.2)).reverse, ?_⟩
        induction L with
        | nil => simp
        | cons hd tl ih =>
          rw [List.map_cons, List.prod_cons, mul_inv_rev, ih, List.map_cons, List.reverse_cons,
            List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          congr 1
          cases hd.2 <;> simp only [Bool.not_false, Bool.not_true,
            signedGen_true, signedGen_false] <;> group }
  have _ : S.Normal := ⟨by
    rintro _ ⟨L, rfl⟩ h
    refine ⟨L.map fun p ↦ (h * p.1, p.2), ?_⟩
    rw [conj_list_prod, List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun p _ ↦ ?_
    simp only [Function.comp_apply]; group⟩
  have hc_mem : c ∈ S := ⟨[(1, true)], by simp⟩
  have hle : Subgroup.normalClosure ({c} : Set (FreeGroup (Fin 2))) ≤ S :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hc_mem)
  exact hle (freeGroup_fin2_comm_normalClosure_eq_lcs_two hw)

/-- Word-length upper bound for a free-group element via a chosen representative word. -/
private noncomputable def freeWordLen (g : FreeGroup (Fin 2)) : ℕ :=
  (Quot.out g).length

/-- Every word `g : FreeGroup (Fin 2)` satisfies a uniform linear Gleason-norm bound in its two
generators with constant `freeWordLen g`. -/
private theorem gleasonNorm_lift_le (g : FreeGroup (Fin 2)) {G : Type*} [Group G] {B : Set G}
    (hBinv : B⁻¹ = B) (a b : G) :
    gleasonNorm B (FreeGroup.lift ![a, b] g) ≤
      (freeWordLen g : ℝ) * (gleasonNorm B a + gleasonNorm B b) := by
  have hg : FreeGroup.mk (Quot.out g) = g := Quot.out_eq g
  conv_lhs => rw [← hg, FreeGroup.lift_mk]
  refine (gleasonNorm_list_prod_le B _).trans ?_
  rw [List.map_map]
  have hterm : ∀ x : Fin 2 × Bool,
      gleasonNorm B (cond x.2 (![a, b] x.1) (![a, b] x.1)⁻¹) ≤
        gleasonNorm B a + gleasonNorm B b := fun ⟨i, s⟩ ↦ by
    have hnorm : gleasonNorm B (cond s (![a, b] i) (![a, b] i)⁻¹) =
        gleasonNorm B (![a, b] i) := by
      cases s
      · exact gleasonNorm_inv hBinv _
      · rfl
    rw [hnorm]
    fin_cases i
    · change gleasonNorm B a ≤ gleasonNorm B a + gleasonNorm B b
      linarith [gleasonNorm_nonneg B b]
    · change gleasonNorm B b ≤ gleasonNorm B a + gleasonNorm B b
      linarith [gleasonNorm_nonneg B a]
  have hle := List.sum_le_length_nsmul
    ((Quot.out g).map fun x ↦ gleasonNorm B (cond x.2 (![a, b] x.1) (![a, b] x.1)⁻¹))
    (gleasonNorm B a + gleasonNorm B b)
    (fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨x, -, rfl⟩
      exact hterm x)
  rw [List.length_map, nsmul_eq_mul] at hle
  exact hle

/-- Every word `w ∈ γ₂(FreeGroup (Fin 2))` admits uniform constants `(Llen, R)` such that on
any symmetric set `B` with escape-sum threshold `δ`, conjugation constant `cConj ≥ 0`, and
commutator constant `cComm`, `gleasonNorm B (FreeGroup.lift ![a, b] w) ≤`
`Llen * cConj * cComm * ν a * ν b` whenever `R * (ν a + ν b) < δ`. -/
theorem exists_gleasonNorm_eval_comm_le {w : FreeGroup (Fin 2)}
    (hw : w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) :
    ∃ (Llen R : ℕ), 1 ≤ R ∧
      ∀ (G : Type*) [Group G] {B : Set G}, B⁻¹ = B →
        ∀ {δ cConj cComm : ℝ}, 0 ≤ cConj →
        (∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B) →
        (∀ k ∈ B, ∀ g : G, gleasonNorm B (k * g * k⁻¹) ≤ cConj * gleasonNorm B g) →
        (∀ g ∈ B, ∀ h ∈ B,
          gleasonNorm B (g * h * g⁻¹ * h⁻¹) ≤ cComm * gleasonNorm B g * gleasonNorm B h) →
        ∀ a b : G,
          (R : ℝ) * (gleasonNorm B a + gleasonNorm B b) < δ →
          gleasonNorm B (FreeGroup.lift ![a, b] w) ≤
            (Llen : ℝ) * cConj * cComm * gleasonNorm B a * gleasonNorm B b := by
  obtain ⟨L, rfl⟩ := exists_conj_comm_decomp_of_mem_lcs_two hw
  let c : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
  let R : ℕ := 1 + (L.map fun p ↦ freeWordLen p.1).sum
  refine ⟨L.length, R, by omega,
    fun G _ B hBinv δ cConj cComm hcConj hδ hconj hcomm a b hsmall ↦ ?_⟩
  let φ : FreeGroup (Fin 2) →* G := FreeGroup.lift ![a, b]
  have ha_nn : 0 ≤ gleasonNorm B a := gleasonNorm_nonneg B a
  have hb_nn : 0 ≤ gleasonNorm B b := gleasonNorm_nonneg B b
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have ha_lt : gleasonNorm B a < δ := by nlinarith
  have hb_lt : gleasonNorm B b < δ := by nlinarith
  have haB : a ∈ B := mem_of_gleasonNorm_lt hδ ha_lt
  have hbB : b ∈ B := mem_of_gleasonNorm_lt hδ hb_lt
  have hφc : gleasonNorm B (φ c) ≤ cComm * gleasonNorm B a * gleasonNorm B b := by
    have heq : φ c = a * b * a⁻¹ * b⁻¹ := by
      simp [φ, c, commutatorElement_def]
    rw [heq]
    exact hcomm a haB b hbB
  rw [map_list_prod, List.map_map]
  refine (gleasonNorm_list_prod_le B _).trans ?_
  rw [List.map_map]
  have hterm : ∀ p ∈ L,
      gleasonNorm B (φ (p.1 * signedGen c p.2 * p.1⁻¹)) ≤
        cConj * cComm * gleasonNorm B a * gleasonNorm B b := by
    intro p hp
    have hCp_le : (freeWordLen p.1 : ℝ) ≤ (R : ℝ) := by
      have hmem : freeWordLen p.1 ∈ L.map fun q ↦ freeWordLen q.1 :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      have hle : freeWordLen p.1 ≤ (L.map fun q ↦ freeWordLen q.1).sum :=
        List.le_sum_of_mem hmem
      exact_mod_cast (by omega : freeWordLen p.1 ≤ R)
    have hφp_B : φ p.1 ∈ B := by
      refine mem_of_gleasonNorm_lt hδ ((gleasonNorm_lift_le p.1 hBinv a b).trans_lt ?_)
      have h1 : (freeWordLen p.1 : ℝ) * (gleasonNorm B a + gleasonNorm B b) ≤
          (R : ℝ) * (gleasonNorm B a + gleasonNorm B b) :=
        mul_le_mul_of_nonneg_right hCp_le (by linarith)
      linarith
    rw [map_mul, map_mul, map_inv]
    have h1 := hconj (φ p.1) hφp_B (φ (signedGen c p.2))
    have h2 : gleasonNorm B (φ (signedGen c p.2)) = gleasonNorm B (φ c) := by
      cases p.2
      · simp only [signedGen_false, map_inv, gleasonNorm_inv hBinv]
      · simp only [signedGen_true]
    rw [h2] at h1
    calc gleasonNorm B (φ p.1 * φ (signedGen c p.2) * (φ p.1)⁻¹)
        ≤ cConj * gleasonNorm B (φ c) := h1
      _ ≤ cConj * (cComm * gleasonNorm B a * gleasonNorm B b) :=
          mul_le_mul_of_nonneg_left hφc hcConj
      _ = cConj * cComm * gleasonNorm B a * gleasonNorm B b := by ring
  have hsum : (L.map (fun p ↦ gleasonNorm B (φ (p.1 * signedGen c p.2 * p.1⁻¹)))).sum ≤
      (L.length : ℝ) * (cConj * cComm * gleasonNorm B a * gleasonNorm B b) := by
    have hle := List.sum_le_length_nsmul
      (L.map (fun p ↦ gleasonNorm B (φ (p.1 * signedGen c p.2 * p.1⁻¹))))
      (cConj * cComm * gleasonNorm B a * gleasonNorm B b)
      (fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact hterm p hp)
    simpa [List.length_map, nsmul_eq_mul] using hle
  calc _ ≤ (L.length : ℝ) * (cConj * cComm * gleasonNorm B a * gleasonNorm B b) := hsum
    _ = (L.length : ℝ) * cConj * cComm * gleasonNorm B a * gleasonNorm B b := by ring

/-- List version of `Group.exists_gleasonNorm_eval_comm_le`: uniform constants `(C, R)` valid
simultaneously for all words `w ∈ L` in a finite list of elements of
`γ₂(FreeGroup (Fin 2))`. -/
theorem exists_gleasonNorm_list_eval_comm_le {L : List (FreeGroup (Fin 2))}
    (hL : ∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) :
    ∃ (C R : ℕ), 1 ≤ R ∧
      ∀ (G : Type*) [Group G] {B : Set G}, B⁻¹ = B →
        ∀ {δ cConj cComm : ℝ}, 0 ≤ cConj → 0 ≤ cComm →
        (∀ L' : List G, (L'.map (escapeNorm B)).sum < δ → L'.prod ∈ B) →
        (∀ k ∈ B, ∀ g : G, gleasonNorm B (k * g * k⁻¹) ≤ cConj * gleasonNorm B g) →
        (∀ g ∈ B, ∀ h ∈ B,
          gleasonNorm B (g * h * g⁻¹ * h⁻¹) ≤ cComm * gleasonNorm B g * gleasonNorm B h) →
        ∀ a b : G,
          (R : ℝ) * (gleasonNorm B a + gleasonNorm B b) < δ →
          ∀ w ∈ L,
            gleasonNorm B (FreeGroup.lift ![a, b] w) ≤
              (C : ℝ) * cConj * cComm * gleasonNorm B a * gleasonNorm B b := by
  induction L with
  | nil =>
    exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw ↦ (List.not_mem_nil hw).elim⟩
  | cons hd tl ih =>
    obtain ⟨C₁, R₁, hR₁, hhd⟩ :=
      exists_gleasonNorm_eval_comm_le (hL hd (List.mem_cons_self ..))
    obtain ⟨C₂, R₂, hR₂, htl⟩ := ih fun w hw ↦ hL w (List.mem_cons_of_mem hd hw)
    refine ⟨max C₁ C₂, max R₁ R₂, le_trans hR₁ (le_max_left R₁ R₂),
      fun G _ B hBinv δ cConj cComm hcConj hcComm hδ hconj hcomm a b hsmall w hw ↦ ?_⟩
    have ha_nn : 0 ≤ gleasonNorm B a := gleasonNorm_nonneg B a
    have hb_nn : 0 ≤ gleasonNorm B b := gleasonNorm_nonneg B b
    have hprod_nn : 0 ≤ cConj * cComm * gleasonNorm B a * gleasonNorm B b :=
      mul_nonneg (mul_nonneg (mul_nonneg hcConj hcComm) ha_nn) hb_nn
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hsm1 : (R₁ : ℝ) * (gleasonNorm B a + gleasonNorm B b) < δ := by
        have hle : (R₁ : ℝ) ≤ ((max R₁ R₂ : ℕ) : ℝ) := by
          exact_mod_cast le_max_left R₁ R₂
        have := mul_le_mul_of_nonneg_right hle (add_nonneg ha_nn hb_nn)
        linarith
      have h1 := hhd G hBinv hcConj hδ hconj hcomm a b hsm1
      have hC_le : (C₁ : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) := by
        exact_mod_cast le_max_left C₁ C₂
      calc gleasonNorm B (FreeGroup.lift ![a, b] w)
          ≤ (C₁ : ℝ) * (cConj * cComm * gleasonNorm B a * gleasonNorm B b) := by linarith
        _ ≤ ((max C₁ C₂ : ℕ) : ℝ) * (cConj * cComm * gleasonNorm B a * gleasonNorm B b) :=
            mul_le_mul_of_nonneg_right hC_le hprod_nn
        _ = ((max C₁ C₂ : ℕ) : ℝ) * cConj * cComm *
              gleasonNorm B a * gleasonNorm B b := by ring
    · have hsm2 : (R₂ : ℝ) * (gleasonNorm B a + gleasonNorm B b) < δ := by
        have hle : (R₂ : ℝ) ≤ ((max R₁ R₂ : ℕ) : ℝ) := by
          exact_mod_cast le_max_right R₁ R₂
        have := mul_le_mul_of_nonneg_right hle (add_nonneg ha_nn hb_nn)
        linarith
      have h2 := htl G hBinv hcConj hcComm hδ hconj hcomm a b hsm2 w hw'
      have hC_le : (C₂ : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) := by
        exact_mod_cast le_max_right C₁ C₂
      calc gleasonNorm B (FreeGroup.lift ![a, b] w)
          ≤ (C₂ : ℝ) * (cConj * cComm * gleasonNorm B a * gleasonNorm B b) := by linarith
        _ ≤ ((max C₁ C₂ : ℕ) : ℝ) * (cConj * cComm * gleasonNorm B a * gleasonNorm B b) :=
            mul_le_mul_of_nonneg_right hC_le hprod_nn
        _ = ((max C₁ C₂ : ℕ) : ℝ) * cConj * cComm *
              gleasonNorm B a * gleasonNorm B b := by ring

/-- Quotient-Gleason-norm wrapper for `Group.exists_gleasonNorm_list_eval_comm_le`. -/
theorem exists_quotGleasonNorm_list_eval_comm_le {L : List (FreeGroup (Fin 2))}
    (hL : ∀ w ∈ L, w ∈ lowerCentralSeriesOne (FreeGroup (Fin 2)) 2) :
    ∃ (C R : ℕ), 1 ≤ R ∧
      ∀ (G : Type*) [Group G] {B : Set G} (hBinv : B⁻¹ = B)
        {δ cConj cComm ρ : ℝ} [(gleasonCoreIn B hBinv ρ).Normal],
        0 ≤ cConj → 0 ≤ cComm →
        (∀ L' : List G, (L'.map (escapeNorm B)).sum < δ → L'.prod ∈ B) →
        (∀ k ∈ B, ∀ g : G, gleasonNorm B (k * g * k⁻¹) ≤ cConj * gleasonNorm B g) →
        (∀ g ∈ B, ∀ h ∈ B,
          gleasonNorm B (g * h * g⁻¹ * h⁻¹) ≤ cComm * gleasonNorm B g * gleasonNorm B h) →
        ∀ a b : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ,
          (R : ℝ) * (quotGleasonNorm B hBinv ρ a + quotGleasonNorm B hBinv ρ b) < δ →
          ∀ w ∈ L,
            quotGleasonNorm B hBinv ρ (FreeGroup.lift ![a, b] w) ≤
              (C : ℝ) * cConj * cComm *
                quotGleasonNorm B hBinv ρ a * quotGleasonNorm B hBinv ρ b := by
  obtain ⟨C, R, hR, hbd⟩ := exists_gleasonNorm_list_eval_comm_le hL
  refine ⟨C, R, hR,
    fun G _ B hBinv δ cConj cComm ρ _ hcConj hcComm hδ hconj hcomm a b hsm w hw ↦ ?_⟩
  obtain ⟨a₀, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b₀, rfl⟩ := QuotientGroup.mk_surjective b
  let Q := gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ
  let π : gleasonBallSubgroup B ρ →* Q := QuotientGroup.mk' (gleasonCoreIn B hBinv ρ)
  have hcomp_π : FreeGroup.lift ![(QuotientGroup.mk a₀ : Q), (QuotientGroup.mk b₀ : Q)] =
      π.comp (FreeGroup.lift ![a₀, b₀]) := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i <;> rfl
  have hcomp_val : (gleasonBallSubgroup B ρ).subtype.comp (FreeGroup.lift ![a₀, b₀]) =
      FreeGroup.lift ![a₀.val, b₀.val] := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i <;> rfl
  have heq : FreeGroup.lift ![(QuotientGroup.mk a₀ : Q), (QuotientGroup.mk b₀ : Q)] w =
      QuotientGroup.mk (FreeGroup.lift ![a₀, b₀] w) := by
    rw [hcomp_π]; rfl
  have hval : (FreeGroup.lift ![a₀, b₀] w).val = FreeGroup.lift ![a₀.val, b₀.val] w :=
    congrArg (fun f : FreeGroup (Fin 2) →* G ↦ f w) hcomp_val
  rw [heq, quotGleasonNorm_mk, hval, quotGleasonNorm_mk, quotGleasonNorm_mk]
  exact hbd G hBinv hcConj hcComm hδ hconj hcomm a₀.val b₀.val hsm w hw

end CommutatorGleasonBounds

end Group
