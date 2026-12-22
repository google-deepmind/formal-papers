module

public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.Basic

/-!
# Two-Step Generic Filter Decomposition and Density Projection

This module develops the generic filter decomposition and density-projection theory for two-step
iterated forcing `Forcing.TwoStep F` (`P * Q`) over a contravariant fibered forcing family
`F : Forcing.FiberedForcing P Q`: the base filter projection `TwoStep.baseFilter`, fiber slice
filter `TwoStep.fiberFilter`, composite filter `TwoStep.compFilter`, canonical filter bijection
`TwoStep.pfilterEquiv`, base decision sets `TwoStep.decisionSet`, and generic fiber slices
`TwoStep.sliceSet`.

## Main declarations

- `Forcing.TwoStep.baseFilter`, `Forcing.TwoStep.mem_baseFilter_def`,
  `Forcing.TwoStep.mem_baseFilter_iff`, `Forcing.TwoStep.mem_baseFilter_iff_inl_mem`,
  `Forcing.TwoStep.mem_of_le_res`
- `Forcing.TwoStep.fiberFilter`, `Forcing.TwoStep.mem_fiberFilter_mkQuot_iff`,
  `Forcing.TwoStep.compFilter`, `Forcing.TwoStep.mem_compFilter_def`,
  `Forcing.TwoStep.mem_compFilter_iff`, `Forcing.TwoStep.baseFilter_compFilter`,
  `Forcing.TwoStep.compFilter_baseFilter_fiberFilter`,
  `Forcing.TwoStep.sigma_baseFilter_fiberFilter_compFilter`, `Forcing.TwoStep.pfilterEquiv`,
  `Forcing.TwoStep.pfilterEquiv_apply`, `Forcing.TwoStep.pfilterEquiv_symm_apply`
- `Forcing.TwoStep.decisionSet`, `Forcing.TwoStep.decisionSet_def`,
  `Forcing.TwoStep.mem_decisionSet_iff`, `Forcing.TwoStep.isLowerSet_decisionSet`,
  `Forcing.TwoStep.isDense_decisionSet`, `Forcing.TwoStep.sliceSet`,
  `Forcing.TwoStep.sliceSet_def`, `Forcing.TwoStep.mem_sliceSet_iff`,
  `Forcing.TwoStep.isDense_sliceSet`, `Forcing.TwoStep.nonempty_inter_compFilter_of_sliceSet`,
  `Forcing.TwoStep.isLowerSet_sliceSet_and_nonempty_inter`
-/

@[expose] public section

universe u v

namespace Forcing
namespace TwoStep

/-! ### Two-step generic filter decomposition and density projection -/

section FilterDecomposition
variable {P : Type u} [Preorder P] {Q : P → Type v}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q)

/-- Base filter projection `π_P(H) : Order.PFilter P` of `H : Order.PFilter (TwoStep F)`,
consisting of all `p : P` admitting `x : Q p` with `⟨p, x⟩ ∈ H` (equivalently `inl F p ∈ H`). -/
def baseFilter (H : Order.PFilter (TwoStep F)) : Order.PFilter P :=
  (Order.IsPFilter.of_def (F := {p : P | ∃ x : Q p, (⟨p, x⟩ : TwoStep F) ∈ H})
    (let ⟨q, hq⟩ := H.nonempty; ⟨q.fst, q.snd, hq⟩)
    (fun p₁ ⟨x₁, h₁⟩ p₂ ⟨x₂, h₂⟩ ↦
      let ⟨r, hrH, ⟨hr₁, _⟩, ⟨hr₂, _⟩⟩ := H.directed ⟨p₁, x₁⟩ h₁ ⟨p₂, x₂⟩ h₂
      ⟨r.fst, ⟨r.snd, hrH⟩, hr₁, hr₂⟩)
    (fun {p₁ p₂} hp ⟨x₁, hx₁⟩ ↦
      ⟨⊤, H.mem_of_le (x := ⟨p₁, x₁⟩) (y := ⟨p₂, ⊤⟩)
        ⟨hp, (F.res_top hp).symm ▸ le_top⟩ hx₁⟩)).toPFilter

theorem mem_baseFilter_def {H : Order.PFilter (TwoStep F)} {p : P} :
    (p ∈ baseFilter F H) = ∃ x : Q p, (⟨p, x⟩ : TwoStep F) ∈ H := rfl

@[simp, grind =] theorem mem_baseFilter_iff {H : Order.PFilter (TwoStep F)} {p : P} :
    p ∈ baseFilter F H ↔ ∃ x : Q p, (⟨p, x⟩ : TwoStep F) ∈ H := Iff.rfl

/-- `p ∈ baseFilter F H` holds if and only if `inl F p ∈ H` (`π_P(H) = ι_P⁻¹(H)`). -/
theorem mem_baseFilter_iff_inl_mem {H : Order.PFilter (TwoStep F)} {p : P} :
    p ∈ baseFilter F H ↔ inl F p ∈ H :=
  ⟨fun ⟨x, hx⟩ ↦ H.mem_of_le (le_inl_fst ⟨p, x⟩) hx, fun h ↦ ⟨⊤, h⟩⟩

/-- Eventual fiber inequality on `baseFilter F H` transfers membership in `H`. -/
theorem mem_of_le_res {H : Order.PFilter (TwoStep F)}
    {p₁ p₂ r : P} (hrG : r ∈ baseFilter F H) (hr₁ : r ≤ p₁) (hr₂ : r ≤ p₂)
    {x₁ : Q p₁} {x₂ : Q p₂} (hle : F.res hr₁ x₁ ≤ F.res hr₂ x₂)
    (hx₁ : (⟨p₁, x₁⟩ : TwoStep F) ∈ H) : (⟨p₂, x₂⟩ : TwoStep F) ∈ H := by
  obtain ⟨w, hwH, hwr, hwx₁⟩ := H.directed (inl F r) ((mem_baseFilter_iff_inl_mem F).mp hrG)
    ⟨p₁, x₁⟩ hx₁
  have hwr' : w.fst ≤ r := hwr.1
  refine H.mem_of_le (x := w) (y := ⟨p₂, x₂⟩) ⟨hwr'.trans hr₂, ?_⟩ hwH
  have h₁ : w.snd ≤ F.res (hwr'.trans hr₁) x₁ := hwx₁.2
  rw [← F.res_trans hwr' hr₁] at h₁
  have h₂ := h₁.trans ((F.res hwr').monotone hle)
  rwa [F.res_trans hwr' hr₂] at h₂

/-- Fiber slice filter `H_G : Order.PFilter (GenericFiber F (baseFilter F H))` consisting of classes
`[(p, x)]_G` with `⟨p, x⟩ ∈ H`. -/
def fiberFilter (H : Order.PFilter (TwoStep F)) :
    Order.PFilter (GenericFiber F (baseFilter F H)) := by
  let S : Set (GenericFiber F (baseFilter F H)) :=
    {u | Quotient.lift (fun v : (p : (baseFilter F H : Set P)) × Q p.val ↦
      (⟨v.1.val, v.2⟩ : TwoStep F) ∈ H)
      (fun u₁ u₂ (huv : (genericFiberSetoid F (baseFilter F H)).r u₁ u₂) ↦
        let ⟨r, hrG, hr₁, hr₂, heq⟩ := huv
        propext ⟨mem_of_le_res F hrG hr₁ hr₂ heq.le, mem_of_le_res F hrG hr₂ hr₁ heq.ge⟩) u}
  refine (Order.IsPFilter.of_def (F := S) ?_ ?_ ?_).toPFilter
  · obtain ⟨q, hq⟩ := H.nonempty
    exact ⟨GenericFiber.mkQuot F (baseFilter F H) q.fst ⟨q.snd, hq⟩ q.snd, hq⟩
  · intro u₁ hu₁ u₂ hu₂
    obtain ⟨p₁, hp₁, x₁, rfl⟩ := GenericFiber.exists_rep u₁
    obtain ⟨p₂, hp₂, x₂, rfl⟩ := GenericFiber.exists_rep u₂
    obtain ⟨w, hwH, hw₁, hw₂⟩ := H.directed ⟨p₁, x₁⟩ hu₁ ⟨p₂, x₂⟩ hu₂
    have hwG : w.fst ∈ baseFilter F H := ⟨w.snd, hwH⟩
    exact ⟨GenericFiber.mkQuot F (baseFilter F H) w.fst hwG w.snd, hwH,
      ⟨w.fst, hwG, le_rfl, hw₁.1, by simpa using hw₁.2⟩,
      ⟨w.fst, hwG, le_rfl, hw₂.1, by simpa using hw₂.2⟩⟩
  · intro u₁ u₂ hle hu₁
    obtain ⟨p₁, hp₁, x₁, rfl⟩ := GenericFiber.exists_rep u₁
    obtain ⟨p₂, hp₂, x₂, rfl⟩ := GenericFiber.exists_rep u₂
    obtain ⟨r, hrG, hr₁, hr₂, hres⟩ := GenericFiber.mkQuot_le_mkQuot_iff.mp hle
    exact mem_of_le_res F hrG hr₁ hr₂ hres hu₁

@[simp, grind =]
theorem mem_fiberFilter_mkQuot_iff {H : Order.PFilter (TwoStep F)}
    {p : P} {hp : p ∈ baseFilter F H} {x : Q p} :
    GenericFiber.mkQuot F (baseFilter F H) p hp x ∈ fiberFilter F H ↔ (⟨p, x⟩ : TwoStep F) ∈ H :=
  Iff.rfl

/-- Composite filter `G * K : Order.PFilter (TwoStep F)` assembled from `G : Order.PFilter P` and
`K : Order.PFilter (GenericFiber F G)`. -/
def compFilter (G : Order.PFilter P) (K : Order.PFilter (GenericFiber F G)) :
    Order.PFilter (TwoStep F) := by
  let S : Set (TwoStep F) :=
    {q : TwoStep F | ∃ hp : q.fst ∈ G, GenericFiber.mkQuot F G q.fst hp q.snd ∈ K}
  refine (Order.IsPFilter.of_def (F := S) ?_ ?_ ?_).toPFilter
  · obtain ⟨u, huK⟩ := K.nonempty
    obtain ⟨p, hp, x, rfl⟩ := GenericFiber.exists_rep u; exact ⟨⟨p, x⟩, hp, huK⟩
  · rintro q₁ ⟨hp₁, hq₁K⟩ q₂ ⟨hp₂, hq₂K⟩
    obtain ⟨u, huK, hu₁, hu₂⟩ := K.directed _ hq₁K _ hq₂K
    obtain ⟨p₃, hp₃, x₃, rfl⟩ := GenericFiber.exists_rep u
    obtain ⟨r₁, hr₁G, hr₁p₃, hr₁q₁, hle₁⟩ := GenericFiber.mkQuot_le_mkQuot_iff.mp hu₁
    obtain ⟨r₂, hr₂G, hr₂p₃, hr₂q₂, hle₂⟩ := GenericFiber.mkQuot_le_mkQuot_iff.mp hu₂
    obtain ⟨r, hrG, hrr₁, hrr₂⟩ := G.directed r₁ hr₁G r₂ hr₂G
    have hrp₃ : r ≤ p₃ := hrr₁.trans hr₁p₃
    have hwK : GenericFiber.mkQuot F G r hrG (F.res hrp₃ x₃) ∈ K := by
      rwa [GenericFiber.mkQuot_res F G hrG hp₃ hrp₃ x₃]
    refine ⟨⟨r, F.res hrp₃ x₃⟩, ⟨hrG, hwK⟩, ⟨hrr₁.trans hr₁q₁, ?_⟩, ⟨hrr₂.trans hr₂q₂, ?_⟩⟩
    · change F.res (hrr₁.trans hr₁p₃) x₃ ≤ F.res (hrr₁.trans hr₁q₁) q₁.snd
      rw [← F.res_trans hrr₁ hr₁q₁, ← F.res_trans hrr₁ hr₁p₃]; exact (F.res hrr₁).monotone hle₁
    · change F.res (hrr₁.trans hr₁p₃) x₃ ≤ F.res (hrr₂.trans hr₂q₂) q₂.snd
      have hres_eq : F.res (hrr₁.trans hr₁p₃) x₃ = F.res (hrr₂.trans hr₂p₃) x₃ := rfl
      rw [hres_eq, ← F.res_trans hrr₂ hr₂q₂, ← F.res_trans hrr₂ hr₂p₃]
      exact (F.res hrr₂).monotone hle₂
  · rintro q₁ q₂ ⟨hp, hres⟩ ⟨hp₁, hq₁K⟩
    exact ⟨G.mem_of_le hp hp₁, K.mem_of_le
      (GenericFiber.mkQuot_le_mkQuot_iff.mpr ⟨q₁.fst, hp₁, le_rfl, hp, by simpa using hres⟩) hq₁K⟩

theorem mem_compFilter_def {G : Order.PFilter P} {K : Order.PFilter (GenericFiber F G)}
    {q : TwoStep F} :
    (q ∈ compFilter F G K) = ∃ hp : q.fst ∈ G, GenericFiber.mkQuot F G q.fst hp q.snd ∈ K := rfl

@[simp, grind =]
theorem mem_compFilter_iff {G : Order.PFilter P} {K : Order.PFilter (GenericFiber F G)}
    {q : TwoStep F} :
    q ∈ compFilter F G K ↔ ∃ hp : q.fst ∈ G, GenericFiber.mkQuot F G q.fst hp q.snd ∈ K := Iff.rfl

/-- Base filter round-trip: `baseFilter F (compFilter F G K) = G`. -/
@[simp]
theorem baseFilter_compFilter (G : Order.PFilter P) (K : Order.PFilter (GenericFiber F G)) :
    baseFilter F (compFilter F G K) = G := by
  ext p; simp only [SetLike.mem_coe, mem_baseFilter_iff, mem_compFilter_iff]
  refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ⟨⊤, hp, ?_⟩⟩
  obtain ⟨_, huK⟩ := K.nonempty; rw [GenericFiber.mkQuot_top]; exact K.mem_of_le le_top huK

/-- Reassembling `baseFilter F H` and `fiberFilter F H` recovers `H`. -/
@[simp]
theorem compFilter_baseFilter_fiberFilter (H : Order.PFilter (TwoStep F)) :
    compFilter F (baseFilter F H) (fiberFilter F H) = H := by
  ext ⟨p, x⟩; simp only [SetLike.mem_coe, mem_compFilter_iff, mem_fiberFilter_mkQuot_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨x, hx⟩, hx⟩⟩

/-- Dependent pair round-trip `(baseFilter F (compFilter F G K), fiberFilter F (compFilter F G K))
= ⟨G, K⟩`. -/
@[simp]
theorem sigma_baseFilter_fiberFilter_compFilter (G : Order.PFilter P)
    (K : Order.PFilter (GenericFiber F G)) :
    (⟨baseFilter F (compFilter F G K), fiberFilter F (compFilter F G K)⟩ :
      (G' : Order.PFilter P) × Order.PFilter (GenericFiber F G')) = ⟨G, K⟩ := by
  have h_eq : ∀ (H : Order.PFilter (TwoStep F)) (G' : Order.PFilter P)
      (K' : Order.PFilter (GenericFiber F G')) (hG : baseFilter F H = G'),
      (∀ (p : P) (hp : p ∈ G') (x : Q p),
        (⟨p, x⟩ : TwoStep F) ∈ H ↔ GenericFiber.mkQuot F G' p hp x ∈ K') →
      (⟨baseFilter F H, fiberFilter F H⟩ :
        (G₀ : Order.PFilter P) × Order.PFilter (GenericFiber F G₀)) = ⟨G', K'⟩ := by
    intro H G' K' hG hiff; cases hG; congr 1; ext u
    obtain ⟨p, hp, x, rfl⟩ := GenericFiber.exists_rep u
    exact (mem_fiberFilter_mkQuot_iff F).trans (hiff p hp x)
  exact h_eq (compFilter F G K) G K (baseFilter_compFilter F G K) fun p hp x ↦
    (mem_compFilter_iff F).trans ⟨fun ⟨_, hK⟩ ↦ hK, fun hK ↦ ⟨hp, hK⟩⟩

/-- Canonical bijection between filters on `TwoStep F` and dependent pairs `(G, K)`. -/
def pfilterEquiv :
    Order.PFilter (TwoStep F) ≃ (G : Order.PFilter P) × Order.PFilter (GenericFiber F G) where
  toFun H := ⟨baseFilter F H, fiberFilter F H⟩
  invFun GK := compFilter F GK.1 GK.2
  left_inv := compFilter_baseFilter_fiberFilter F
  right_inv := fun ⟨G, K⟩ ↦ sigma_baseFilter_fiberFilter_compFilter F G K

@[simp, grind =] theorem pfilterEquiv_apply (H : Order.PFilter (TwoStep F)) :
    pfilterEquiv F H = ⟨baseFilter F H, fiberFilter F H⟩ := rfl

@[simp, grind =] theorem pfilterEquiv_symm_apply
    (GK : (G : Order.PFilter P) × Order.PFilter (GenericFiber F G)) :
    (pfilterEquiv F).symm GK = compFilter F GK.1 GK.2 := rfl

/-- Base decision set `E_{D, q} ⊆ P` for `D : Set (TwoStep F)` and `q : TwoStep F`. -/
def decisionSet (D : Set (TwoStep F)) (q : TwoStep F) : Set P :=
  {r : P | (r ≤ q.fst ∧ ∃ y : Q r, (⟨r, y⟩ : TwoStep F) ≤ q ∧ (⟨r, y⟩ : TwoStep F) ∈ D) ∨
    ¬ Compat r q.fst}

theorem decisionSet_def (D : Set (TwoStep F)) (q : TwoStep F) : decisionSet F D q =
    {r : P | (r ≤ q.fst ∧ ∃ y : Q r, (⟨r, y⟩ : TwoStep F) ≤ q ∧ (⟨r, y⟩ : TwoStep F) ∈ D) ∨
      ¬ Compat r q.fst} := rfl

@[simp, grind =] theorem mem_decisionSet_iff {D : Set (TwoStep F)} {q : TwoStep F} {r : P} :
    r ∈ decisionSet F D q ↔
      (r ≤ q.fst ∧ ∃ y : Q r, (⟨r, y⟩ : TwoStep F) ≤ q ∧ (⟨r, y⟩ : TwoStep F) ∈ D) ∨
        ¬ Compat r q.fst := Iff.rfl

/-- Whenever `D` is a lower subset of `TwoStep F`, `decisionSet F D q` is a lower subset of `P`. -/
theorem isLowerSet_decisionSet {D : Set (TwoStep F)} (hD : IsLowerSet D) (q : TwoStep F) :
    IsLowerSet (decisionSet F D q) := fun r r' hr'r hr ↦ hr.imp
  (fun ⟨hrq, y, hyq, hyD⟩ ↦
    have hstep : (⟨r', F.res hr'r y⟩ : TwoStep F) ≤ ⟨r, y⟩ := ⟨hr'r, le_rfl⟩
    ⟨hr'r.trans hrq, F.res hr'r y, hstep.trans hyq, hD hstep hyD⟩)
  (fun hincompat hc ↦ hincompat (hc.of_le_left hr'r))

/-- Whenever `D` is dense in `TwoStep F`, `decisionSet F D q` is dense in `P`. -/
theorem isDense_decisionSet {D : Set (TwoStep F)} (hD : IsDense D) (q : TwoStep F) :
    IsDense (decisionSet F D q) := by
  rw [isDense_iff] at hD ⊢; intro p
  by_cases hc : Compat p q.fst
  · obtain ⟨q₁, hq₁p, hq₁q⟩ := compat_iff.mp hc
    obtain ⟨w, hw, hwD⟩ := hD ⟨q₁, F.res hq₁q q.snd⟩
    have hwfst : w.fst ≤ q.fst := hw.1.trans hq₁q
    exact ⟨w.fst, hw.1.trans hq₁p, Or.inl ⟨hwfst, w.snd,
      ⟨hwfst, hw.2.trans_eq (F.res_trans hw.1 hq₁q q.snd)⟩, hwD⟩⟩
  · exact ⟨p, le_rfl, Or.inr hc⟩

/-- Fiber slice `D / G ⊆ GenericFiber F G` of `D : Set (TwoStep F)` over `G : Order.PFilter P`. -/
def sliceSet (G : Order.PFilter P) (D : Set (TwoStep F)) : Set (GenericFiber F G) :=
  {u | ∃ (p : P) (hp : p ∈ G) (x : Q p), GenericFiber.mkQuot F G p hp x = u ∧ ⟨p, x⟩ ∈ D}

theorem sliceSet_def (G : Order.PFilter P) (D : Set (TwoStep F)) : sliceSet F G D =
    {u | ∃ (p : P) (hp : p ∈ G) (x : Q p), GenericFiber.mkQuot F G p hp x = u ∧ ⟨p, x⟩ ∈ D} := rfl

@[simp, grind =]
theorem mem_sliceSet_iff {G : Order.PFilter P} {D : Set (TwoStep F)} {u : GenericFiber F G} :
    u ∈ sliceSet F G D ↔
      ∃ (p : P) (hp : p ∈ G) (x : Q p), GenericFiber.mkQuot F G p hp x = u ∧ ⟨p, x⟩ ∈ D := Iff.rfl

/-- If `G` meets `decisionSet F D q` for all `q : TwoStep F`, then `sliceSet F G D` is dense in
`GenericFiber F G`. -/
theorem isDense_sliceSet {G : Order.PFilter P} {D : Set (TwoStep F)}
    (hG : ∀ q : TwoStep F, (decisionSet F D q ∩ (G : Set P)).Nonempty) :
    IsDense (sliceSet F G D) := by
  rw [isDense_iff]; intro u
  obtain ⟨p, hpG, x, rfl⟩ := GenericFiber.exists_rep u
  obtain ⟨r, hr_dec, hrG⟩ := hG ⟨p, x⟩
  rcases hr_dec with ⟨hrp, y, hy, hyD⟩ | hincompat
  · exact ⟨GenericFiber.mkQuot F G r hrG y,
      GenericFiber.mkQuot_le_mkQuot_iff.mpr ⟨r, hrG, le_rfl, hrp, by simpa using hy.2⟩,
      r, hrG, y, rfl, hyD⟩
  · exact False.elim (hincompat (G.compat hrG hpG))

/-- If `K : Order.PFilter (GenericFiber F G)` meets `sliceSet F G D`, then `compFilter F G K` meets
`D`. -/
theorem nonempty_inter_compFilter_of_sliceSet {G : Order.PFilter P}
    {K : Order.PFilter (GenericFiber F G)} {D : Set (TwoStep F)}
    (hK : (sliceSet F G D ∩ (K : Set (GenericFiber F G))).Nonempty) :
    (D ∩ (compFilter F G K : Set (TwoStep F))).Nonempty :=
  let ⟨_, ⟨p, hpG, x, rfl, hxD⟩, hxK⟩ := hK
  ⟨⟨p, x⟩, hxD, (mem_compFilter_iff F).mpr ⟨hpG, hxK⟩⟩

/-- Downward-closed generic slice lifting: if `IsLowerSet D` and `K` meets `sliceSet F G D`, then
`sliceSet F G D` is a lower set in `GenericFiber F G` and `compFilter F G K` meets `D`. -/
theorem isLowerSet_sliceSet_and_nonempty_inter {G : Order.PFilter P}
    {K : Order.PFilter (GenericFiber F G)} {D : Set (TwoStep F)} (hlow : IsLowerSet D)
    (hK : (sliceSet F G D ∩ (K : Set (GenericFiber F G))).Nonempty) :
    IsLowerSet (sliceSet F G D) ∧ (D ∩ (compFilter F G K : Set (TwoStep F))).Nonempty := by
  refine ⟨fun u v hvu ⟨p, hpG, x, hux, hxD⟩ ↦ ?_, nonempty_inter_compFilter_of_sliceSet F hK⟩
  subst hux; obtain ⟨q, hqG, y, rfl⟩ := GenericFiber.exists_rep v
  obtain ⟨r, hrG, hrq, hrp, hres⟩ := GenericFiber.mkQuot_le_mkQuot_iff.mp hvu
  exact ⟨r, hrG, F.res hrq y, GenericFiber.mkQuot_res F G hrG hqG hrq y,
    hlow (a := ⟨p, x⟩) (b := ⟨r, F.res hrq y⟩) ⟨hrp, hres⟩ hxD⟩
end FilterDecomposition

end TwoStep
end Forcing
