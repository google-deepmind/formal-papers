module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic

/-!
# Bowditch Tight-Geodesic Families, Dyadic Bisection, and Tree Realization

This module develops Bowditch tight-geodesic families (`SimpleGraph.IsTightGeodesicFamily` and
`SimpleGraph.HasTightGeodesics`): isomorphism invariance, self-contained dyadic-bisection Hausdorff
stability proving Rips and Gromov hyperbolicity from a tight-geodesic family, unconditional tree
realization without local finiteness, and the integer line witness.

## Main declarations

- `SimpleGraph.IsTightGeodesicFamily`, `SimpleGraph.HasTightGeodesics`,
  `SimpleGraph.Iso.hasTightGeodesics_iff`
- `SimpleGraph.IsTightGeodesicFamily.isRipsHyperbolicWith`,
  `SimpleGraph.HasTightGeodesics.isRipsHyperbolic`,
  `SimpleGraph.HasTightGeodesics.isGromovHyperbolic`
- `SimpleGraph.IsTree.isTightGeodesicFamily`, `SimpleGraph.IsTree.hasTightGeodesics`,
  `SimpleGraph.hasTightGeodesics_addCayley_int_singleton_one`
-/

@[expose] public section

namespace SimpleGraph

section TightGeodesics

/-- A Bowditch tight-geodesic family on a simple graph `G` with slimness constant `δ`, tubular
cutoff `k₀`, and tubular slice cardinality bound `N : ℕ → ℕ` (Bowditch 2008, *Invent. Math.*
171(2), 281–300, Theorem 1.2; Bell–Fujiwara 2008, *Geom. Topol.* 12(1), 21–43). -/
def IsTightGeodesicFamily {V : Type*} (G : SimpleGraph V) (T : ∀ x y : V, Set (G.Walk x y))
    (δ k₀ : ℕ) (N : ℕ → ℕ) : Prop :=
  G.Connected ∧
    (∀ x y : V, (T x y).Nonempty) ∧
    (∀ ⦃x y : V⦄ ⦃p : G.Walk x y⦄, p ∈ T x y → p.IsGeodesic) ∧
    (∀ ⦃x y : V⦄ ⦃p : G.Walk x y⦄, p ∈ T x y → p.reverse ∈ T y x) ∧
    (∀ ⦃x y x' y' : V⦄ ⦃p : G.Walk x y⦄ ⦃q : G.Walk x' y'⦄,
      p ∈ T x y → q.IsSubwalk p → q ∈ T x' y') ∧
    (∀ ⦃x y z : V⦄ ⦃p₁ : G.Walk x y⦄ ⦃p₂ : G.Walk x z⦄ ⦃p₃ : G.Walk z y⦄,
      p₁ ∈ T x y → p₂ ∈ T x z → p₃ ∈ T z y →
      ∀ w ∈ p₁.support, ∃ u : V, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧ G.dist w u ≤ δ) ∧
    (∀ (x y z : V) (r d : ℕ), 2 * r + k₀ + d ≤ G.dist z x → 2 * r + k₀ + d ≤ G.dist z y →
      ∃ F : Finset V, (F : Set V) = {v : V | G.dist z v ≤ d ∧
        ∃ x' y' : V, G.dist x x' ≤ r ∧ G.dist y y' ≤ r ∧
          ∃ p ∈ T x' y', v ∈ p.support} ∧ F.card ≤ N d)

/-- Definitional unfolding of `SimpleGraph.IsTightGeodesicFamily`. -/
theorem isTightGeodesicFamily_def {V : Type*} (G : SimpleGraph V)
    (T : ∀ x y : V, Set (G.Walk x y)) (δ k₀ : ℕ) (N : ℕ → ℕ) :
    G.IsTightGeodesicFamily T δ k₀ N =
      (G.Connected ∧ (∀ x y : V, (T x y).Nonempty) ∧
        (∀ ⦃x y : V⦄ ⦃p : G.Walk x y⦄, p ∈ T x y → p.IsGeodesic) ∧
        (∀ ⦃x y : V⦄ ⦃p : G.Walk x y⦄, p ∈ T x y → p.reverse ∈ T y x) ∧
        (∀ ⦃x y x' y' : V⦄ ⦃p : G.Walk x y⦄ ⦃q : G.Walk x' y'⦄,
          p ∈ T x y → q.IsSubwalk p → q ∈ T x' y') ∧
        (∀ ⦃x y z : V⦄ ⦃p₁ : G.Walk x y⦄ ⦃p₂ : G.Walk x z⦄ ⦃p₃ : G.Walk z y⦄,
          p₁ ∈ T x y → p₂ ∈ T x z → p₃ ∈ T z y →
          ∀ w ∈ p₁.support, ∃ u : V, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧ G.dist w u ≤ δ) ∧
        (∀ (x y z : V) (r d : ℕ), 2 * r + k₀ + d ≤ G.dist z x → 2 * r + k₀ + d ≤ G.dist z y →
          ∃ F : Finset V, (F : Set V) = {v : V | G.dist z v ≤ d ∧
            ∃ x' y' : V, G.dist x x' ≤ r ∧ G.dist y y' ≤ r ∧
              ∃ p ∈ T x' y', v ∈ p.support} ∧ F.card ≤ N d)) := rfl

/-- Characterization of `SimpleGraph.IsTightGeodesicFamily`. -/
@[simp, grind =]
theorem isTightGeodesicFamily_iff {V : Type*} {G : SimpleGraph V}
    {T : ∀ x y : V, Set (G.Walk x y)} {δ k₀ : ℕ} {N : ℕ → ℕ} :
    G.IsTightGeodesicFamily T δ k₀ N ↔
      G.Connected ∧ (∀ x y : V, (T x y).Nonempty) ∧
        (∀ ⦃x y : V⦄ ⦃p : G.Walk x y⦄, p ∈ T x y → p.IsGeodesic) ∧
        (∀ ⦃x y : V⦄ ⦃p : G.Walk x y⦄, p ∈ T x y → p.reverse ∈ T y x) ∧
        (∀ ⦃x y x' y' : V⦄ ⦃p : G.Walk x y⦄ ⦃q : G.Walk x' y'⦄,
          p ∈ T x y → q.IsSubwalk p → q ∈ T x' y') ∧
        (∀ ⦃x y z : V⦄ ⦃p₁ : G.Walk x y⦄ ⦃p₂ : G.Walk x z⦄ ⦃p₃ : G.Walk z y⦄,
          p₁ ∈ T x y → p₂ ∈ T x z → p₃ ∈ T z y →
          ∀ w ∈ p₁.support, ∃ u : V, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧ G.dist w u ≤ δ) ∧
        (∀ (x y z : V) (r d : ℕ), 2 * r + k₀ + d ≤ G.dist z x → 2 * r + k₀ + d ≤ G.dist z y →
          ∃ F : Finset V, (F : Set V) = {v : V | G.dist z v ≤ d ∧
            ∃ x' y' : V, G.dist x x' ≤ r ∧ G.dist y y' ≤ r ∧
              ∃ p ∈ T x' y', v ∈ p.support} ∧ F.card ≤ N d) := Iff.rfl

/-- A simple graph `G` admits Bowditch tight geodesics if it carries a `IsTightGeodesicFamily`. -/
def HasTightGeodesics {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ T δ k₀ N, G.IsTightGeodesicFamily T δ k₀ N

/-- Definitional unfolding of `SimpleGraph.HasTightGeodesics`. -/
theorem hasTightGeodesics_def {V : Type*} (G : SimpleGraph V) :
    G.HasTightGeodesics = ∃ T δ k₀ N, G.IsTightGeodesicFamily T δ k₀ N := rfl

/-- Characterization of `SimpleGraph.HasTightGeodesics`. -/
@[simp, grind =]
theorem hasTightGeodesics_iff {V : Type*} {G : SimpleGraph V} :
    G.HasTightGeodesics ↔ ∃ T δ k₀ N, G.IsTightGeodesicFamily T δ k₀ N := Iff.rfl

/-- Every simple graph equipped with a Bowditch tight-geodesic family is connected. -/
theorem IsTightGeodesicFamily.connected {V : Type*} {G : SimpleGraph V}
    {T : ∀ x y : V, Set (G.Walk x y)} {δ k₀ : ℕ} {N : ℕ → ℕ}
    (h : G.IsTightGeodesicFamily T δ k₀ N) : G.Connected := h.1

/-- Packaging a concrete `IsTightGeodesicFamily` into `HasTightGeodesics`. -/
theorem IsTightGeodesicFamily.hasTightGeodesics {V : Type*} {G : SimpleGraph V}
    {T : ∀ x y : V, Set (G.Walk x y)} {δ k₀ : ℕ} {N : ℕ → ℕ}
    (h : G.IsTightGeodesicFamily T δ k₀ N) : G.HasTightGeodesics := ⟨T, δ, k₀, N, h⟩

/-- Every simple graph admitting a Bowditch tight-geodesic family is connected. -/
theorem HasTightGeodesics.connected {V : Type*} {G : SimpleGraph V} (h : G.HasTightGeodesics) :
    G.Connected := by rcases h with ⟨_, _, _, _, hT⟩; exact hT.connected

private lemma walk_map_iso_symm_toHom_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    ∀ {u v : V} (p : G.Walk u v),
      (p.map e.toHom).map e.symm.toHom =
        p.copy (e.symm_apply_apply u).symm (e.symm_apply_apply v).symm
  | _, _, .nil => Walk.ext_support (by simp)
  | _, _, .cons _ q => Walk.ext_support (by simp [walk_map_iso_symm_toHom_copy e q])

private lemma walk_isSubwalk_map_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H →g G) {x y x' y' : W} {p : H.Walk x y} {q : H.Walk x' y'} (h : q.IsSubwalk p) :
    (q.map f).IsSubwalk (p.map f) := by
  rcases h with ⟨r₁, r₂, rfl⟩; exact ⟨r₁.map f, r₂.map f, by simp⟩

private lemma hasTightGeodesics_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.HasTightGeodesics) : H.HasTightGeodesics := by
  classical
  rcases hG with ⟨T, δ, k₀, N, hconn, hne, hgeo, hrev, hsub, hslim, htub⟩
  let TH (x y : W) : Set (H.Walk x y) := {p | p.map e.symm.toHom ∈ T (e.symm x) (e.symm y)}
  refine ⟨TH, δ, k₀, N, e.connected_iff.mp hconn, fun x y ↦ ?_,
    fun {x y p} hp ↦ by simpa [Walk.isGeodesic_iff] using hgeo hp,
    fun {x y p} hp ↦ ?_, fun {x y x' y' p q} hp hqp ↦ hsub hp (walk_isSubwalk_map_hom _ hqp),
    fun {x y z p₁ p₂ p₃} hp₁ hp₂ hp₃ w hw ↦ ?_, fun x y z r d hzx hzy ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hne (e.symm x) (e.symm y)
    refine ⟨(q.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y), ?_⟩
    change ((q.map e.toHom).copy _ _).map e.symm.toHom ∈ T (e.symm x) (e.symm y)
    rw [Walk.map_copy, walk_map_iso_symm_toHom_copy, Walk.copy_copy, Walk.copy_rfl_rfl]; exact hq
  · change p.reverse.map e.symm.toHom ∈ T (e.symm y) (e.symm x)
    rw [← Walk.reverse_map]; exact hrev hp
  · obtain ⟨u, hu, hdu⟩ := hslim hp₁ hp₂ hp₃ (e.symm w)
      (by rw [Walk.support_map]; exact List.mem_map_of_mem hw)
    refine ⟨e u, ?_, by simpa [← e.dist_eq (e.symm w) u] using hdu⟩
    rcases hu with hu₂ | hu₃ <;> rw [Walk.support_map] at *
    · obtain ⟨u₁, hu₁, heq⟩ := List.mem_map.mp hu₂; exact Or.inl (by simpa [← heq] using hu₁)
    · obtain ⟨u₁, hu₁, heq⟩ := List.mem_map.mp hu₃; exact Or.inr (by simpa [← heq] using hu₁)
  · obtain ⟨F, hF_eq, hF_card⟩ := htub (e.symm x) (e.symm y) (e.symm z) r d
      (by simpa using hzx) (by simpa using hzy)
    refine ⟨F.image e, ?_, Finset.card_image_le.trans hF_card⟩
    ext v; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; constructor
    · rintro ⟨u, huF, rfl⟩
      have hu : u ∈ (F : Set V) := huF; rw [hF_eq] at hu
      rcases hu with ⟨hdu, x', y', hxx', hyy', p, hp, hup⟩
      refine ⟨by simpa [← e.dist_eq] using hdu, e x', e y',
        by simpa [← e.dist_eq] using hxx', by simpa [← e.dist_eq] using hyy', p.map e.toHom, ?_, ?_⟩
      · change (p.map e.toHom).map e.symm.toHom ∈ T (e.symm (e x')) (e.symm (e y'))
        rw [walk_map_iso_symm_toHom_copy]; exact hsub hp ((Walk.isSubwalk_rfl p).copy _ _ rfl rfl)
      · rw [Walk.support_map]; exact List.mem_map_of_mem hup
    · rintro ⟨hdv, x', y', hxx', hyy', p, hp, hvp⟩; refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      change e.symm v ∈ (F : Set V); rw [hF_eq]
      exact ⟨by simpa using hdv, e.symm x', e.symm y', by simpa using hxx',
        by simpa using hyy', p.map e.symm.toHom, hp,
        by rw [Walk.support_map]; exact List.mem_map_of_mem hvp⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasTightGeodesics`. -/
theorem Iso.hasTightGeodesics_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.HasTightGeodesics ↔ H.HasTightGeodesics :=
  ⟨hasTightGeodesics_of_iso e, hasTightGeodesics_of_iso e.symm⟩

private lemma mem_endpoints_of_length_le_one {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length ≤ 1) (hw : w ∈ p.support) : w = u ∨ w = v := by
  cases p with
  | nil => left; simpa using hw
  | cons _ q => cases q with | nil => simpa using hw | cons _ _ => simp at hp

private lemma exists_mem_support_dist_le_dyadic {V : Type*} {G : SimpleGraph V}
    {T : ∀ x y : V, Set (G.Walk x y)} {δ k₀ : ℕ} {N : ℕ → ℕ}
    (hT : G.IsTightGeodesicFamily T δ k₀ N) :
    ∀ (k : ℕ) {u v : V} (α : G.Walk u v) (_ : α.length ≤ 2 ^ k)
      {σ : G.Walk u v} (_ : σ ∈ T u v) {w : V} (_ : w ∈ σ.support),
      ∃ z ∈ α.support, G.dist w z ≤ k * δ + 1
  | 0, u, v, α, hα, σ, hσ, w, hw => by
    have hlen : σ.length ≤ 1 := by
      have := dist_le α; have hgeo := Walk.isGeodesic_iff.mp (hT.2.2.1 hσ); omega
    rcases mem_endpoints_of_length_le_one σ hlen hw with rfl | rfl
    · exact ⟨w, α.start_mem_support, by simp⟩
    · exact ⟨w, α.end_mem_support, by simp⟩
  | k + 1, u, v, α, hα, σ, hσ, w, hw => by
    have hα₂ : (α.drop (2 ^ k)).length ≤ 2 ^ k := by
      rw [Walk.drop_length]; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    obtain ⟨σ₁, hσ₁⟩ := hT.2.1 u (α.getVert (2 ^ k))
    obtain ⟨σ₂, hσ₂⟩ := hT.2.1 (α.getVert (2 ^ k)) v
    obtain ⟨w', hw', hww'⟩ := hT.2.2.2.2.2.1 hσ hσ₁ hσ₂ w hw
    rcases hw' with hw'₁ | hw'₂
    · obtain ⟨z, hz, hw'z⟩ := exists_mem_support_dist_le_dyadic hT k
        (α.take (2 ^ k)) (by simp) hσ₁ hw'₁
      refine ⟨z, (α.isSubwalk_take (2 ^ k)).support_subset hz, ?_⟩
      calc G.dist w z ≤ G.dist w w' + G.dist w' z := hT.1.dist_triangle
        _ ≤ δ + (k * δ + 1) := Nat.add_le_add hww' hw'z
        _ = (k + 1) * δ + 1 := by ring
    · obtain ⟨z, hz, hw'z⟩ := exists_mem_support_dist_le_dyadic hT k
        (α.drop (2 ^ k)) hα₂ hσ₂ hw'₂
      refine ⟨z, (α.isSubwalk_drop (2 ^ k)).support_subset hz, ?_⟩
      calc G.dist w z ≤ G.dist w w' + G.dist w' z := hT.1.dist_triangle
        _ ≤ δ + (k * δ + 1) := Nat.add_le_add hww' hw'z
        _ = (k + 1) * δ + 1 := by ring

private lemma two_pow_eight_mul_sub_four_ge (m : ℕ) (hm : 1 ≤ m) :
    8 * m ^ 2 ≤ 2 ^ (8 * m - 4) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 8 * (1 + (d + 1)) - 4 = (8 * (1 + d) - 4) + 8 by omega, Nat.pow_add]
    exact (by nlinarith : 8 * (1 + (d + 1)) ^ 2 ≤ 8 * (1 + d) ^ 2 * 2 ^ 8).trans
      (Nat.mul_le_mul_right (2 ^ 8) (ih (by omega)))

private lemma dyadic_bound_of_pow_lt {δ k D : ℕ}
    (hpow : 2 ^ (k - 4) < D) (hD : D ≤ k * δ + 1) : k ≤ 8 * δ + 7 := by
  by_contra! hgt
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k = 8 * (δ + 1) + r := ⟨k - 8 * (δ + 1), by omega⟩
  have h1 : (r + 1) * (8 * (δ + 1) ^ 2) ≤ 2 ^ (k - 4) := by
    rw [show k - 4 = (8 * (δ + 1) - 4) + r by omega, Nat.pow_add, mul_comm (2 ^ _)]
    exact Nat.mul_le_mul r.lt_two_pow_self (two_pow_eight_mul_sub_four_ge (δ + 1) (by omega))
  have hdiff : (r + 1) * (8 * (δ + 1) ^ 2) =
      ((8 * (δ + 1) + r) * δ + 1) + (7 + 8 * δ + 8 * r + 15 * r * δ + 8 * r * δ ^ 2) := by ring
  rw [hr] at hD; omega

private lemma exists_pow_two_ge_eight_mul (D : ℕ) (hD : 2 ≤ D) :
    ∃ k : ℕ, 4 ≤ k ∧ 8 * D ≤ 2 ^ k ∧ 2 ^ (k - 4) < D := by
  let k : ℕ := Nat.clog 2 (8 * D)
  have hk_ge : 4 ≤ k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (show 2 ^ 3 < 8 * D by omega)
  have hlt : 2 ^ (k - 1) < 8 * D := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
  have hpow4 : 8 * 2 ^ (k - 4) = 2 ^ (k - 1) := by
    rw [show k - 1 = (k - 4) + 3 by omega, Nat.pow_add]; ring
  exact ⟨k, hk_ge, Nat.le_pow_clog (by omega) (8 * D), by omega⟩

private lemma exists_geodesic_subwalk_between_mem {V : Type*} {G : SimpleGraph V} {x y p q : V}
    {γ : G.Walk x y} (hγ : γ.IsGeodesic) (hp : p ∈ γ.support) (hq : q ∈ γ.support) :
    ∃ sub : G.Walk p q, (∀ z ∈ sub.support, z ∈ γ.support) ∧ sub.length = G.dist p q := by
  obtain ⟨ip, hip_lt, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨iq, hiq_lt, rfl⟩ := List.mem_iff_getElem.mp hq
  have hip_len : ip ≤ γ.length := by have := Walk.length_support γ; omega
  have hiq_len : iq ≤ γ.length := by have := Walk.length_support γ; omega
  rw [← γ.getVert_eq_support_getElem hip_len, ← γ.getVert_eq_support_getElem hiq_len]
  rcases le_total ip iq with hipq | hiqp
  · have heq : (γ.drop ip).getVert (iq - ip) = γ.getVert iq := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le hipq]
    have hsub := (((γ.drop ip).isSubwalk_take (iq - ip)).trans
      (γ.isSubwalk_drop ip)).copy rfl heq rfl rfl
    exact ⟨_, fun z hz ↦ hsub.support_subset hz, Walk.isGeodesic_iff.mp (hγ.subwalk hsub)⟩
  · have heq : (γ.drop iq).getVert (ip - iq) = γ.getVert ip := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le hiqp]
    have hsub := (((γ.drop iq).isSubwalk_take (ip - iq)).trans
      (γ.isSubwalk_drop iq)).copy rfl heq rfl rfl
    refine ⟨(((γ.drop iq).take (ip - iq)).copy rfl heq).reverse, fun z hz ↦ ?_,
      by rw [Walk.length_reverse, Walk.isGeodesic_iff.mp (hγ.subwalk hsub), SimpleGraph.dist_comm]⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz; exact hsub.support_subset hz

private lemma dist_start_le_length_of_mem_geodesic {V : Type*} {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} (hp : p.IsGeodesic) (hz : z ∈ p.support) : G.dist u z ≤ p.length := by
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hz
  have hi_le : i ≤ p.length := by have := Walk.length_support p; omega
  rw [← p.getVert_eq_support_getElem hi_le]
  have hd : G.dist u (p.getVert i) = i := by simpa using hp.dist_getVert (Nat.zero_le i) hi_le
  omega

private lemma tight_to_geodesic_hausdorff {V : Type*} {G : SimpleGraph V}
    {T : ∀ x y : V, Set (G.Walk x y)} {δ k₀ : ℕ} {N : ℕ → ℕ}
    (hT : G.IsTightGeodesicFamily T δ k₀ N) {x y : V}
    {τ : G.Walk x y} (hτ : τ ∈ T x y) {γ : G.Walk x y} (hγ : γ.IsGeodesic) :
    ∀ w ∈ τ.support, ∃ z ∈ γ.support, G.dist w z ≤ 8 * δ ^ 2 + 7 * δ + 1 := by
  classical
  let f (w : V) : ℕ := sInf {d : ℕ | ∃ z ∈ γ.support, G.dist w z = d}
  have hf_mem : ∀ w : V, ∃ z ∈ γ.support, G.dist w z = f w := fun w ↦
    Nat.sInf_mem (s := {d : ℕ | ∃ z ∈ γ.support, G.dist w z = d})
      ⟨G.dist w x, x, γ.start_mem_support, rfl⟩
  have hf_le : ∀ w z : V, z ∈ γ.support → f w ≤ G.dist w z := fun _ z hz ↦ Nat.sInf_le ⟨z, hz, rfl⟩
  let S : Finset ℕ := τ.support.toFinset.image f
  have hS_ne : S.Nonempty :=
    ⟨f x, Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr τ.start_mem_support, rfl⟩⟩
  let D : ℕ := S.max' hS_ne
  have hD_ge : ∀ w ∈ τ.support, f w ≤ D := fun w hw ↦
    Finset.le_max' S (f w) (Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, rfl⟩)
  obtain ⟨w₀, hw₀_mem, hfw₀⟩ : ∃ w₀ ∈ τ.support, f w₀ = D := by
    obtain ⟨w₀, hw₀, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
    exact ⟨w₀, List.mem_toFinset.mp hw₀, hEq⟩
  suffices hD_bound : D ≤ 8 * δ ^ 2 + 7 * δ + 1 by
    intro w hw; obtain ⟨z, hz, hdz⟩ := hf_mem w
    exact ⟨z, hz, hdz.le.trans ((hD_ge w hw).trans hD_bound)⟩
  by_cases hD1 : D ≤ 1
  · omega
  obtain ⟨t₀, ht₀_lt, rfl⟩ := List.mem_iff_getElem.mp hw₀_mem
  have ht₀_len : t₀ ≤ τ.length := by have := Walk.length_support τ; omega
  let w := τ.getVert t₀
  have hget₀ : τ.support[t₀]'ht₀_lt = w := (τ.getVert_eq_support_getElem ht₀_len).symm
  have hfw : f w = D := hget₀ ▸ hfw₀
  have hτ_geo : τ.IsGeodesic := hT.2.2.1 hτ
  let a : ℕ := t₀ - 2 * D; let b : ℕ := min τ.length (t₀ + 2 * D)
  have hab : a ≤ b := by omega
  have hb_len : b ≤ τ.length := Nat.min_le_left _ _
  have hat₀ : a ≤ t₀ := Nat.sub_le _ _
  have ht₀b : t₀ ≤ b := le_min ht₀_len (by omega)
  let u := τ.getVert a; let v := τ.getVert b
  have heq_sub : (τ.drop a).getVert (b - a) = v := by
    dsimp only [v]; rw [Walk.drop_getVert, Nat.add_sub_of_le hab]
  let σ : G.Walk u v := ((τ.drop a).take (b - a)).copy rfl heq_sub
  have hσ_mem : σ ∈ T u v := hT.2.2.2.2.1 hτ
    ((((τ.drop a).isSubwalk_take (b - a)).trans (τ.isSubwalk_drop a)).copy rfl heq_sub rfl rfl)
  have hw_in_σ : w ∈ σ.support := by
    have hgv : σ.getVert (t₀ - a) = w := by
      dsimp only [σ, w]
      rw [Walk.getVert_copy, Walk.take_getVert, min_eq_right (by omega), Walk.drop_getVert,
        Nat.add_sub_of_le hat₀]
    exact hgv ▸ σ.getVert_mem_support (t₀ - a)
  obtain ⟨p', hp'_mem, hp'_end, hdp'⟩ : ∃ p' ∈ γ.support, (a = 0 → p' = x) ∧ G.dist u p' ≤ D := by
    by_cases ha0 : a = 0
    · refine ⟨x, γ.start_mem_support, fun _ ↦ rfl, ?_⟩
      have : u = x := by dsimp only [u]; rw [ha0, Walk.getVert_zero]
      rw [this, SimpleGraph.dist_self]; omega
    · obtain ⟨p', hp', hdp⟩ := hf_mem u
      exact ⟨p', hp', fun h ↦ absurd h ha0, hdp.le.trans (hD_ge u (τ.getVert_mem_support a))⟩
  obtain ⟨q', hq'_mem, hq'_end, hdq'⟩ :
      ∃ q' ∈ γ.support, (b = τ.length → q' = y) ∧ G.dist v q' ≤ D := by
    by_cases hb_eq : b = τ.length
    · refine ⟨y, γ.end_mem_support, fun _ ↦ rfl, ?_⟩
      have : v = y := by dsimp only [v]; rw [hb_eq, Walk.getVert_length]
      rw [this, SimpleGraph.dist_self]; omega
    · obtain ⟨q', hq', hdq⟩ := hf_mem v
      exact ⟨q', hq', fun h ↦ absurd h hb_eq, hdq.le.trans (hD_ge v (τ.getVert_mem_support b))⟩
  obtain ⟨γ_pq, hγ_pq_supp, hγ_pq_len⟩ := exists_geodesic_subwalk_between_mem hγ hp'_mem hq'_mem
  let β₁ := hT.1.geodesicWalk u p'; let β₂ := hT.1.geodesicWalk q' v
  let α : G.Walk u v := β₁.append (γ_pq.append β₂)
  have hα_len : α.length ≤ 8 * D := by
    have : G.dist u v = b - a := hτ_geo.dist_getVert hab hb_len
    have : b - a ≤ 4 * D := by dsimp only [a, b]; omega
    have ht1 := hT.1.dist_triangle (u := p') (v := u) (w := q')
    have := hT.1.dist_triangle (u := u) (v := v) (w := q')
    rw [SimpleGraph.dist_comm (u := p') (v := u)] at ht1
    dsimp only [α, β₁, β₂]
    rw [Walk.length_append, Walk.length_append, hT.1.geodesicWalk_length,
      hT.1.geodesicWalk_length, hγ_pq_len, SimpleGraph.dist_comm (u := q') (v := v)]; omega
  obtain ⟨k, _, hk_ge, hk_lt⟩ := exists_pow_two_ge_eight_mul D (by omega)
  obtain ⟨z, hz_mem, hwz⟩ :=
    exists_mem_support_dist_le_dyadic hT k α (hα_len.trans hk_ge) hσ_mem hw_in_σ
  have hD_le_k : D ≤ k * δ + 1 := by
    by_contra! hlt; have hwz_lt : G.dist w z < D := hwz.trans_lt hlt
    rw [Walk.support_append] at hz_mem
    rcases List.mem_append.mp hz_mem with hz₁ | hz_rest
    · by_cases ha0 : a = 0
      · have hp_x := hp'_end ha0
        have hu_x : u = x := by dsimp only [u]; rw [ha0, Walk.getVert_zero]
        have hlen₁ : β₁.length ≤ 1 := by
          rw [hT.1.geodesicWalk_length, hu_x, hp_x, SimpleGraph.dist_self]; omega
        have := hfw ▸ hf_le w x γ.start_mem_support
        rcases mem_endpoints_of_length_le_one β₁ hlen₁ hz₁ with rfl | rfl <;>
          [rw [hu_x] at hwz_lt; rw [hp_x] at hwz_lt] <;> omega
      · have : G.dist u w = 2 * D := by
          have := hτ_geo.dist_getVert hat₀ ht₀_len; dsimp only [u, w, a] at this ha0 ⊢; omega
        have : G.dist u z ≤ D := (dist_start_le_length_of_mem_geodesic
          (hT.1.isGeodesic_geodesicWalk u p') hz₁).trans (by rw [hT.1.geodesicWalk_length]; omega)
        have htri := hT.1.dist_triangle (u := u) (v := z) (w := w)
        rw [SimpleGraph.dist_comm (u := z) (v := w)] at htri; omega
    · have hz_rest' : z ∈ (γ_pq.append β₂).support := List.tail_subset _ hz_rest
      rw [Walk.support_append] at hz_rest'
      rcases List.mem_append.mp hz_rest' with hz_mid | hz₂
      · have := hfw ▸ hf_le w z (hγ_pq_supp z hz_mid); omega
      · have hz₂' : z ∈ β₂.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]; exact List.tail_subset _ hz₂
        by_cases hb_eq : b = τ.length
        · have hq_y := hq'_end hb_eq
          have hv_y : v = y := by dsimp only [v]; rw [hb_eq, Walk.getVert_length]
          have hlen₂ : β₂.reverse.length ≤ 1 := by
            rw [Walk.length_reverse, hT.1.geodesicWalk_length, hq_y, hv_y, SimpleGraph.dist_self]
            omega
          have := hfw ▸ hf_le w y γ.end_mem_support
          rcases mem_endpoints_of_length_le_one β₂.reverse hlen₂ hz₂' with rfl | rfl <;>
            [rw [hv_y] at hwz_lt; rw [hq_y] at hwz_lt] <;> omega
        · have : G.dist w v = 2 * D := by
            have := hτ_geo.dist_getVert ht₀b hb_len; dsimp only [v, w, b] at this hb_eq ⊢; omega
          have : G.dist v z ≤ D := (dist_start_le_length_of_mem_geodesic
            (hT.1.isGeodesic_geodesicWalk q' v).reverse hz₂').trans
            (by rw [Walk.length_reverse, hT.1.geodesicWalk_length, SimpleGraph.dist_comm]; omega)
          have htri := hT.1.dist_triangle (u := w) (v := z) (w := v)
          rw [SimpleGraph.dist_comm (u := z) (v := v)] at htri; omega
  have hk_le : k ≤ 8 * δ + 7 := dyadic_bound_of_pow_lt hk_lt hD_le_k
  calc D ≤ k * δ + 1 := hD_le_k
    _ ≤ (8 * δ + 7) * δ + 1 := by gcongr
    _ = 8 * δ ^ 2 + 7 * δ + 1 := by ring

private lemma discrete_ivt_nat {n R : ℕ} {s : ℕ → ℕ}
    (hs0 : s 0 = 0) (hsn : s n = n)
    (hstep : ∀ t < n, s (t + 1) ≤ s t + (2 * R + 1) ∧ s t ≤ s (t + 1) + (2 * R + 1)) :
    ∀ m ≤ n, ∃ t ≤ n, m ≤ s t + R ∧ s t ≤ m + R := by
  intro m hm
  by_cases hmn : m = n
  · exact ⟨n, le_rfl, by omega, by omega⟩
  have h_exists : ∃ t ≤ n, m ≤ s t := ⟨n, le_rfl, by omega⟩
  classical
  set t₁ := Nat.find h_exists
  obtain ⟨ht₁_le, hmt₁⟩ := Nat.find_spec h_exists
  change t₁ ≤ n at ht₁_le; change m ≤ s t₁ at hmt₁
  by_cases ht0 : t₁ = 0
  · refine ⟨0, Nat.zero_le n, ?_, by omega⟩; rw [ht0, hs0] at hmt₁; omega
  · have ht₁_pos : 0 < t₁ := Nat.pos_of_ne_zero ht0
    have := Nat.find_min h_exists (show t₁ - 1 < t₁ by omega)
    have hstep₀ := hstep (t₁ - 1) (by omega)
    rw [Nat.sub_add_cancel ht₁_pos] at hstep₀
    exact if hmid : s t₁ ≤ m + R then ⟨t₁, ht₁_le, by omega, hmid⟩
      else ⟨t₁ - 1, by omega, by omega, by omega⟩

private lemma geodesic_to_geodesic_hausdorff {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V} {τ γ : G.Walk x y}
    (hτ : τ.IsGeodesic) (hγ : γ.IsGeodesic) {R : ℕ}
    (hsub : ∀ w ∈ τ.support, ∃ z ∈ γ.support, G.dist w z ≤ R) :
    ∀ z ∈ γ.support, ∃ w ∈ τ.support, G.dist z w ≤ 2 * R := by
  classical
  set n := γ.length
  have hlen_eq : τ.length = n := by
    have := Walk.isGeodesic_iff.mp hτ; have := Walk.isGeodesic_iff.mp hγ; omega
  have hex : ∀ t ≤ n, ∃ s ≤ n, G.dist (τ.getVert t) (γ.getVert s) ≤ R := fun t _ ↦ by
    obtain ⟨z, hz, hdz⟩ := hsub (τ.getVert t) (τ.getVert_mem_support t)
    obtain ⟨s, hs_lt, rfl⟩ := List.mem_iff_getElem.mp hz
    have hs_le : s ≤ n := by have := Walk.length_support γ; omega
    exact ⟨s, hs_le, by rwa [γ.getVert_eq_support_getElem hs_le]⟩
  let s (t : ℕ) : ℕ := if t = 0 then 0 else if ht : t < n then (hex t ht.le).choose else n
  have hs0 : s 0 = 0 := by simp [s]
  have hsn : s n = n := by
    dsimp only [s]; split_ifs with h0 hlt
    · exact h0.symm
    · exact absurd hlt (lt_irrefl n)
    · rfl
  have hs_spec : ∀ t ≤ n, s t ≤ n ∧ G.dist (τ.getVert t) (γ.getVert (s t)) ≤ R := by
    intro t ht; dsimp only [s]; split_ifs with h0 hlt
    · subst h0; simp
    · exact (hex t hlt.le).choose_spec
    · have htn : t = n := by omega
      subst htn; refine ⟨le_rfl, ?_⟩
      have hτn : τ.getVert n = y := by rw [← hlen_eq, Walk.getVert_length]
      rw [hτn, Walk.getVert_length γ, SimpleGraph.dist_self]; omega
  have hstep : ∀ t < n, s (t + 1) ≤ s t + (2 * R + 1) ∧ s t ≤ s (t + 1) + (2 * R + 1) := by
    intro t ht
    obtain ⟨hst_le, hdt⟩ := hs_spec t ht.le
    obtain ⟨hst1_le, hdt1⟩ := hs_spec (t + 1) (by omega)
    have hd_τ : G.dist (τ.getVert t) (τ.getVert (t + 1)) = 1 := by
      have : G.dist (τ.getVert t) (τ.getVert (t + 1)) = (t + 1) - t :=
        hτ.dist_getVert (Nat.le_succ t) (by rw [hlen_eq]; exact Nat.succ_le_of_lt ht)
      omega
    have ht1 := hconn.dist_triangle
      (u := γ.getVert (s t)) (v := τ.getVert t) (w := γ.getVert (s (t + 1)))
    have := hconn.dist_triangle
      (u := τ.getVert t) (v := τ.getVert (t + 1)) (w := γ.getVert (s (t + 1)))
    rw [SimpleGraph.dist_comm (u := γ.getVert (s t)) (v := τ.getVert t)] at ht1
    rcases le_total (s t) (s (t + 1)) with hle | hle
    · have : G.dist (γ.getVert (s t)) (γ.getVert (s (t + 1))) = s (t + 1) - s t :=
        hγ.dist_getVert hle hst1_le
      omega
    · have hd_γ : G.dist (γ.getVert (s (t + 1))) (γ.getVert (s t)) = s t - s (t + 1) :=
        hγ.dist_getVert hle hst_le
      rw [SimpleGraph.dist_comm] at hd_γ; omega
  have hivt := discrete_ivt_nat hs0 hsn hstep
  intro z hz
  obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp hz
  have hm_le : m ≤ n := by have := Walk.length_support γ; omega
  rw [← γ.getVert_eq_support_getElem hm_le]
  obtain ⟨t, ht_le, hm1, hm2⟩ := hivt m hm_le
  obtain ⟨hst_le, hdt⟩ := hs_spec t ht_le
  refine ⟨τ.getVert t, τ.getVert_mem_support t, ?_⟩
  have : G.dist (γ.getVert m) (γ.getVert (s t)) ≤ R := by
    rcases le_total m (s t) with hle | hle
    · have : G.dist (γ.getVert m) (γ.getVert (s t)) = s t - m := hγ.dist_getVert hle hst_le
      omega
    · have hd_γ : G.dist (γ.getVert (s t)) (γ.getVert m) = m - s t := hγ.dist_getVert hle hm_le
      rw [SimpleGraph.dist_comm] at hd_γ; omega
  have := hconn.dist_triangle (u := γ.getVert m) (v := γ.getVert (s t)) (w := τ.getVert t)
  rw [SimpleGraph.dist_comm (u := τ.getVert t) (v := γ.getVert (s t))] at hdt; omega

/-- Every Bowditch tight-geodesic family on `G` with slimness constant `δ` implies that `G` is
`(3 * (8 * δ ^ 2 + 7 * δ + 1) + δ)`-Rips hyperbolic, proved directly via dyadic bisection. -/
theorem IsTightGeodesicFamily.isRipsHyperbolicWith {V : Type*} {G : SimpleGraph V}
    {T : ∀ x y : V, Set (G.Walk x y)} {δ k₀ : ℕ} {N : ℕ → ℕ}
    (hT : G.IsTightGeodesicFamily T δ k₀ N) :
    G.IsRipsHyperbolicWith (3 * (8 * δ ^ 2 + 7 * δ + 1) + δ) := by
  refine isRipsHyperbolicWith_iff.mpr ⟨hT.1, fun x y z p₁ p₂ p₃ hp₁ hp₂ hp₃ w hw ↦ ?_⟩
  obtain ⟨τ₁, hτ₁⟩ := hT.2.1 x y; obtain ⟨τ₂, hτ₂⟩ := hT.2.1 x z; obtain ⟨τ₃, hτ₃⟩ := hT.2.1 z y
  obtain ⟨w₁, hw₁_mem, hdw₁⟩ := geodesic_to_geodesic_hausdorff hT.1 (hT.2.2.1 hτ₁) hp₁
    (tight_to_geodesic_hausdorff hT hτ₁ hp₁) w hw
  obtain ⟨w₂, hw₂_mem, hdw₂⟩ := hT.2.2.2.2.2.1 hτ₁ hτ₂ hτ₃ w₁ hw₁_mem
  rcases hw₂_mem with hw₂_in₂ | hw₂_in₃
  · obtain ⟨u, hu_mem, hdu⟩ := tight_to_geodesic_hausdorff hT hτ₂ hp₂ w₂ hw₂_in₂
    have := hT.1.dist_triangle (u := w) (v := w₁) (w := u)
    have := hT.1.dist_triangle (u := w₁) (v := w₂) (w := u)
    exact ⟨u, Or.inl hu_mem, by omega⟩
  · obtain ⟨u, hu_mem, hdu⟩ := tight_to_geodesic_hausdorff hT hτ₃ hp₃ w₂ hw₂_in₃
    have := hT.1.dist_triangle (u := w) (v := w₁) (w := u)
    have := hT.1.dist_triangle (u := w₁) (v := w₂) (w := u)
    exact ⟨u, Or.inr hu_mem, by omega⟩

/-- Every simple graph admitting a Bowditch tight-geodesic family is Rips hyperbolic. -/
theorem HasTightGeodesics.isRipsHyperbolic {V : Type*} {G : SimpleGraph V}
    (h : G.HasTightGeodesics) : G.IsRipsHyperbolic := by
  rcases h with ⟨_, _, _, _, hT⟩; exact hT.isRipsHyperbolicWith.isRipsHyperbolic

/-- Every simple graph admitting a Bowditch tight-geodesic family has a Gromov hyperbolic
shortest-walk vertex metric space. -/
theorem HasTightGeodesics.isGromovHyperbolic {V : Type*} {G : SimpleGraph V}
    (h : G.HasTightGeodesics) :
    @Metric.IsGromovHyperbolic V h.connected.metricSpace.toPseudoMetricSpace :=
  (h.connected.isRipsHyperbolic_iff_isGromovHyperbolic).mp h.isRipsHyperbolic

private lemma exists_finset_ball_inter_geodesic {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {x y : V} {p₀ : G.Walk x y} (hp₀ : p₀.IsGeodesic) (z : V) (r : ℕ) :
    ∃ F : Finset V,
      (F : Set V) = {v : V | G.dist z v ≤ r ∧ v ∈ p₀.support} ∧ F.card ≤ 2 * r + 1 := by
  classical
  let S : Set ℕ := {i : ℕ | i ≤ p₀.length ∧ G.dist z (p₀.getVert i) ≤ r}
  by_cases hS : S.Nonempty
  · let i₀ : ℕ := sInf S
    have hi₀_mem : i₀ ∈ S := Nat.sInf_mem hS
    let I : Finset ℕ := (Finset.Icc i₀ (i₀ + 2 * r)).filter
      fun i ↦ i ≤ p₀.length ∧ G.dist z (p₀.getVert i) ≤ r
    refine ⟨I.image p₀.getVert, ?_, ?_⟩
    · ext v; constructor
      · intro hv; rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨i, hiI, rfl⟩
        exact ⟨(Finset.mem_filter.mp hiI).2.2, p₀.getVert_mem_support i⟩
      · rintro ⟨hdist, hv_mem⟩
        obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hv_mem
        have hi_len : i ≤ p₀.length := by have := Walk.length_support p₀; omega
        rw [← p₀.getVert_eq_support_getElem hi_len] at hdist ⊢
        have hi₀_le : i₀ ≤ i := Nat.sInf_le ⟨hi_len, hdist⟩
        have := hp₀.dist_getVert hi₀_le hi_len
        have htri := hconn.dist_triangle (u := p₀.getVert i₀) (v := z) (w := p₀.getVert i)
        rw [SimpleGraph.dist_comm (u := p₀.getVert i₀) (v := z)] at htri
        have hi_ub : i ≤ i₀ + 2 * r := by have := hi₀_mem.2; omega
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi₀_le, hi_ub⟩, hi_len, hdist⟩, rfl⟩)
    · calc (I.image p₀.getVert).card ≤ I.card := Finset.card_image_le
        _ ≤ (Finset.Icc i₀ (i₀ + 2 * r)).card := Finset.card_filter_le _ _
        _ = 2 * r + 1 := by rw [Nat.card_Icc]; omega
  · refine ⟨∅, ?_, by simp⟩
    ext v; simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff,
      not_and]; intro hdist hv_mem
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hv_mem
    have hi_len : i ≤ p₀.length := by have := Walk.length_support p₀; omega
    rw [← p₀.getVert_eq_support_getElem hi_len] at hdist; exact hS ⟨i, hi_len, hdist⟩

/-- Every combinatorial tree (`G.IsTree`, without assuming local finiteness) admits a Bowditch
tight-geodesic family consisting of all geodesic walks with `δ = 0`, `k₀ = 1`, and
`N(r) = 2 * r + 1`. -/
theorem IsTree.isTightGeodesicFamily {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) :
    G.IsTightGeodesicFamily (fun x y ↦ {p : G.Walk x y | p.IsGeodesic}) 0 1
      (fun r ↦ 2 * r + 1) := by
  classical
  refine ⟨hT.connected,
    fun x y ↦ ⟨hT.connected.geodesicWalk x y, hT.connected.isGeodesic_geodesicWalk x y⟩,
    fun _ _ _ hp ↦ hp, fun _ _ _ hp ↦ hp.reverse, fun _ _ _ _ _ _ hp hq ↦ hp.subwalk hq,
    fun {x y z p₁ p₂ p₃} hp₁ _ _ w hw ↦ ?_, fun x y z r d hzx hzy ↦ ?_⟩
  · have hp₁_eq : p₁ = (p₂.append p₃).toPath.val := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path x y).elim ⟨p₁, hp₁.isPath⟩ (p₂.append p₃).toPath)
    have hw_app := Walk.support_toPath_subset_support _ (hp₁_eq ▸ hw)
    rw [Walk.support_append] at hw_app
    rcases List.mem_append.mp hw_app with hw₂ | hw₃
    · exact ⟨w, Or.inl hw₂, by simp⟩
    · exact ⟨w, Or.inr (List.tail_subset _ hw₃), by simp⟩
  · let p₀ := hT.connected.geodesicWalk x y
    have hp₀ := hT.connected.isGeodesic_geodesicWalk x y
    obtain ⟨F, hF_eq, hF_card⟩ := exists_finset_ball_inter_geodesic hT.connected hp₀ z d
    refine ⟨F, hF_eq.trans ?_, hF_card⟩
    ext v; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hzv; constructor
    · exact fun hv ↦ ⟨x, y, by simp, by simp, p₀, hp₀, hv⟩
    · rintro ⟨x', y', hxx', hyy', p', hp', hv⟩
      let qx := hT.connected.geodesicWalk x x'; let qy := hT.connected.geodesicWalk y y'
      let W : G.Walk x' y' := qx.reverse.append (p₀.append qy)
      have hp'_eq : p' = W.toPath.val :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x' y').elim ⟨p', hp'.isPath⟩ W.toPath)
      have hvW : v ∈ W.support := Walk.support_toPath_subset_support W (hp'_eq ▸ hv)
      rw [Walk.support_append] at hvW
      rcases List.mem_append.mp hvW with hvx | hv_rest
      · rw [Walk.support_reverse, List.mem_reverse] at hvx
        have := (dist_start_le_length_of_mem_geodesic
          (hT.connected.isGeodesic_geodesicWalk x x') hvx).trans
          (hT.connected.geodesicWalk_length x x' ▸ hxx')
        have htri := hT.connected.dist_triangle (u := z) (v := v) (w := x)
        rw [SimpleGraph.dist_comm (u := v) (v := x)] at htri; omega
      · have hv_rest' : v ∈ (p₀.append qy).support := List.tail_subset _ hv_rest
        rw [Walk.support_append] at hv_rest'
        rcases List.mem_append.mp hv_rest' with hv₀ | hvy
        · exact hv₀
        · have := (dist_start_le_length_of_mem_geodesic
            (hT.connected.isGeodesic_geodesicWalk y y') (List.tail_subset _ hvy)).trans
            (hT.connected.geodesicWalk_length y y' ▸ hyy')
          have htri := hT.connected.dist_triangle (u := z) (v := v) (w := y)
          rw [SimpleGraph.dist_comm (u := v) (v := y)] at htri; omega

/-- Every combinatorial tree (`G.IsTree`) admits a Bowditch tight-geodesic family. -/
theorem IsTree.hasTightGeodesics {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) :
    G.HasTightGeodesics :=
  hT.isTightGeodesicFamily.hasTightGeodesics

/-- Positive `[Nontrivial]` witness: the bi-infinite integer line `SimpleGraph.addCayley {(1 : ℤ)}`
admits a Bowditch tight-geodesic family. -/
theorem hasTightGeodesics_addCayley_int_singleton_one :
    (addCayley {(1 : ℤ)}).HasTightGeodesics :=
  isTree_addCayley_int_singleton_one.hasTightGeodesics

end TightGeodesics

end SimpleGraph
