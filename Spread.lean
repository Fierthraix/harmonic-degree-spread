/-!
# Degree spread and the harmonic index

Gupta, arXiv:2606.15761v3, section 7. How can degree disparity control
the minimum cardinality of a maximal matching divided by the harmonic index?

* upper and saturation_upper apply to a fixed graph and every integer
  b at least four such that the degree spread is at most b squared.
* family_lower proves the companion bound on a bipartite family.
* square_family and optimal prove sharpness of the leading coefficient.
* unique_ratio verifies independence of denominator in the integer model.

Graphs are finite lists of oriented representatives of unordered edges.
Simple excludes loops, repetitions and a reversed copy of an edge.
The upper bound needs no simplicity assumption. The lower examples are
proved simple and connected. We use only Lean's implicit Init library.
-/
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

/-! ## The tangent estimate for individual edges -/

namespace Spread

theorem square (t : Int) : 0 ≤ t*t := by
  by_cases ht : 0 ≤ t
  · exact Int.mul_nonneg ht ht
  · have h : 0 ≤ -t := by omega
    have h' := Int.mul_nonneg h h
    grind

def pay (L x : Int) := 2*(L-x)
def credit (L x : Int) := (x-1)*pay L x

theorem outside (L x y w K : Int) (hk : 0<K) (hx : 1≤x) (hy : 1≤y)
    (hw : (x+y)*w=2*K) : K*(pay L x + pay L y) ≤ L*L*w := by
  apply Int.le_of_mul_le_mul_left (a:=x+y) _ (by omega)
  have h := Int.mul_nonneg (show 0 ≤ 2*K by omega) (square (L-x-y))
  have he : (x+y)*(L*L*w) = 2*K*(L*L) := by rw [← hw];grind
  rw [he]
  unfold pay
  grind

theorem small (u r L x : Int) (hu : 6 ≤ u) (hr : r=u+6) (he : L=u*r)
    (hx : 1 ≤ x) (hb : x ≤ 2*r) :
    2*(x-1)*L*L ≤ r*(r-3)*credit L x := by
  have h1 := Int.mul_nonneg (show 0 ≤ r-3 by omega) (show 0 ≤ 2*r-x by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ u-6 by omega) (show 0 ≤ r by omega)
  have hd : 0 ≤ (r-3)*(L-x) - u*u*r := by
    subst L r
    grind
  have h3 := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ 2*(x-1) by omega)
    (show 0 ≤ r by omega)) hd
  unfold credit pay
  subst L
  grind

theorem large (u r L x : Int) (hu : 6 ≤ u) (hr : r=u+6) (he : L=u*r)
    (hx : 2*r ≤ x) (hb : x ≤ u*u) :
    4*L*L ≤ r*credit L x := by
  have h1 := Int.mul_nonneg (show 0 ≤ x-2*r by omega) (show 0 ≤ u*u-x by omega)
  have h2 := Int.mul_le_mul (show u ≤ 4*u-11 by omega) (show r ≤ x by omega)
    (by omega) (by omega)
  have hd : 0 ≤ (x-1)*(L-x)-2*r*u*u := by
    subst L r
    grind
  have h3 := Int.mul_nonneg (show 0 ≤ 2*r by omega) hd
  unfold credit pay
  subst L
  grind

theorem both (u r L x y : Int) (hu : 6 ≤ u) (hr : r=u+6) (he : L=u*r)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (bx : x ≤ 2*r) (by' : y ≤ 2*r) :
    (x+y)*(4*L*L) ≤ r*(2*L*L+(x+y)*(credit L x+credit L y)) := by
  have h1 := small u r L x hu hr he hx bx
  have h2 := small u r L y hu hr he hy by'
  have h3 := Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add h1 h2) (show 0 ≤ x+y by omega)
  have h4 := Int.mul_nonneg (square L)
    (Int.add_nonneg (square (x+y-r+2)) (show 0 ≤ r-4 by omega))
  apply Int.le_of_mul_le_mul_left (a:=r-3) _ (by omega)
  grind

theorem pair (u r L x y : Int) (hu : 6 ≤ u) (hr : r=u+6) (he : L=u*r)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (bx : x ≤ u*u) (by' : y ≤ u*u) :
    (x+y)*(4*L*L) ≤ r*(2*L*L+(x+y)*(credit L x+credit L y)) := by
  by_cases h : x ≤ 2*r ∧ y ≤ 2*r
  · exact both u r L x y hu hr he hx hy h.1 h.2
  have hL : u*u ≤ L := by
    rw [he,hr,Int.mul_add]
    omega
  have pos : ∀ z, 1 ≤ z → z ≤ u*u → 0 ≤ r*credit L z := by
    intro z hz hle
    unfold credit pay
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have ha : 4*L*L ≤ r*credit L x + r*credit L y := by
    by_cases ht : 2*r ≤ x
    · have := large u r L x hu hr he ht bx
      have := pos y hy by'
      omega
    · have := large u r L y hu hr he (by omega) by'
      have := pos x hx bx
      omega
  have h1 := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ x+y by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ 2*r by omega) (square L)
  grind

end Spread

/-! ## A payment rule for each degree interval -/

namespace Spread

/-- A local rule for weight units K and degree interval [d,U]. -/
structure Rule (d U r K C : Int) (f : Int → Int) : Prop where
  scale : 0 < C
  sign : 0 < r
  ok : ∀ x, d ≤ x → x ≤ U → 0 ≤ f x
  off : ∀ x y w, d ≤ x → x ≤ U → d ≤ y → y ≤ U →
    (x+y)*w=2*K → K*(f x + f y) ≤ C*w
  on : ∀ x y w, d ≤ x → x ≤ U → d ≤ y → y ≤ U →
    (x+y)*w=2*K → 4*K*C ≤ r*(C*w + K*((x-1)*f x + (y-1)*f y))

theorem rescale (t r L g K w : Int) (ht : 0 < t) (hk : 0 < K)
    (hw : t*w=2*K) (h : t*(4*L*L) ≤ r*(2*L*L+t*g)) :
    4*K*(L*L) ≤ r*(L*L*w+K*g) := by
  apply Int.le_of_mul_le_mul_left _ ht
  have h1 := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ K by omega)
  have eq : t*(r*(L*L*w+K*g))=r*(L*L*(2*K)+t*K*g) := by rw [← hw];grind
  rw [eq]
  grind

theorem low (d U u K : Int) (hd : 1 ≤ d) (hu : 6 ≤ u)
    (hb : U ≤ u*u) (hk : 0 < K) :
    ∃ C f, Rule d U (u+6) K C f := by
  let r := u+6
  let L := u*r
  have hr : r=u+6 := rfl
  have he : L=u*r := rfl
  have hl : 0 < L := Int.mul_pos (by omega) (by omega)
  refine ⟨L*L,pay L,Int.mul_pos hl hl,by omega,?_,?_,?_⟩
  · intro x _ h
    have hh : u*u ≤ L := by rw [he,hr,Int.mul_add];omega
    unfold pay
    omega
  · intro x y w hx _ hy _ hw
    exact outside L x y w K hk (by omega) (by omega) hw
  · intro x y w hx bx hy by' hw
    have h := pair u r L x y hu hr he (by omega) (by omega) (by omega) (by omega)
    exact rescale (x+y) r L (credit L x+credit L y) K w (by omega) hk hw h

theorem high (d b K : Int) (hd : 4*b ≤ d) (hb : 4 ≤ b) (hk : 0 < K) :
    ∃ C f, Rule d (d+b*b) (b+8) K C f := by
  let C := 2*(d+b*b)
  have hsq := square b
  have hC : C=2*(d+b*b) := rfl
  have hp : ∀ x y w : Int, d ≤ x → x ≤ d+b*b → d ≤ y → y ≤ d+b*b →
      (x+y)*w=2*K → 2*K ≤ C*w := by
    intro x y w hx bx hy by' hw
    have hw' : 0 ≤ w := by
      apply Int.le_of_mul_le_mul_left (a:=x+y) _ (by omega)
      rw [Int.mul_zero,hw]
      omega
    have := Int.mul_le_mul_of_nonneg_right (show x+y ≤ C by omega) hw'
    omega
  refine ⟨C,fun _ => 1,by omega,by omega,by intros;decide,?_,?_⟩
  · intro x y w hx bx hy by' hw
    have := hp x y w hx bx hy by' hw
    grind
  · intro x y w hx bx hy by' hw
    have he := hp x y w hx bx hy by' hw
    have h1 := Int.mul_le_mul_of_nonneg_left (show 2*d ≤ x+y by omega)
      (show 0 ≤ K by omega)
    have h2 : 2*K*d ≤ C*w+K*((x-1)*1+(y-1)*1) := by grind
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ b+8 by omega)
    have h4 := Int.mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ d-4*b by omega)
    have h5 := Int.mul_nonneg (show 0 ≤ K by omega)
      (show 0 ≤ (b+8)*d - 2*C by grind)
    grind

theorem obtain_rule (d b K : Int) (hd : 1 ≤ d) (hb : 4 ≤ b) (hk : 0 < K) :
    ∃ C f, Rule d (d+b*b) (b+8) K C f := by
  by_cases h : 4*b ≤ d
  · exact high d b K h hb hk
  · have hU : d+b*b ≤ (b+2)*(b+2) := by grind
    rw [show b+8=b+2+6 by omega]
    exact low d (d+b*b) (b+2) K hd (by omega) hU hk

end Spread

/-! ## Double counting endpoint payments -/

namespace Spread

open List
variable {V : Type} [DecidableEq V]
abbrev Edges (V : Type) := List (V × V)

def ends : Edges V → List V
  | [] => []
  | e::es => e.1 :: e.2 :: ends es

def total {α : Type} (s : List α) (f : α → Int) := (s.map f).sum

theorem total_cons {α : Type} (a : α) (s : List α) (f : α → Int) :
    total (a::s) f = f a + total s f := by simp [total]

def deg (M R : Edges V) (v : V) : Int :=
  ((ends M).count v : Int) + ((ends R).count v : Int)

theorem count_one {m : List V} (h : m.Nodup) {v : V} (hv : v ∈ m) : m.count v = 1 := by
  induction m with
  | nil => simp at hv
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := nodup_cons.mp h
    rw [count_cons]
    rcases mem_cons.mp hv with eq|hm
    · subst x
      simp [count_eq_zero_of_not_mem hx]
    · have he : x ≠ v := by intro e;subst x;exact hx hm
      simp [he,ih hl hm]

def offered (S : List V) (v : V) (f : V → Int) :=
  if v ∈ S then f v else 0

theorem add_unit (m : List V) (h : m.Nodup) (v : V) (l : List V) (f : V → Int) :
    total m (fun x => ((v::l).count x : Int)*f x) =
      offered m v f + total m (fun x => (l.count x : Int)*f x) := by
  induction m with
  | nil => simp [total,offered]
  | cons x m ih =>
    obtain ⟨hx,hm⟩ := nodup_cons.mp h
    rw [total_cons,total_cons,ih hm,count_cons]
    by_cases e : v=x
    · subst v
      simp [offered,hx]
      grind
    · simp [offered,e]
      grind

theorem pay_at_most (m : List V) (h : m.Nodup) (l : List V) (f : V → Int)
    (pos : ∀ v, 0 ≤ f v) :
    total m (fun x => (l.count x : Int)*f x) ≤ total l f := by
  induction l with
  | nil =>
    have hz : ∀ s : List V, total s (fun _ => 0) = 0 := by
      intro s
      induction s with
      | nil => rfl
      | cons a s ih => rw [total_cons,ih];decide
    simp only [count_nil,Int.ofNat_zero,Int.zero_mul,hz]
    exact Int.le_refl _
  | cons v l ih =>
    rw [add_unit m h,total_cons]
    apply Int.add_le_add _ ih
    unfold offered
    split
    · exact Int.le_refl _
    · exact pos v

def Weight (M R : Edges V) (K : Int) (w : V × V → Int) :=
  ∀ e ∈ M ++ R, (deg M R e.1 + deg M R e.2)*w e = 2*K

variable {d U r K C : Int} {f : Int → Int}

omit [DecidableEq V] in
theorem sum_off (q : Rule d U r K C f) (l : Edges V) (a : V → Int)
    (w : V × V → Int) (bound : ∀ v, d ≤ a v ∧ a v ≤ U)
    (hw : ∀ e ∈ l, (a e.1 + a e.2)*w e = 2*K) :
    K * total (ends l) (fun v => f (a v)) ≤ C * total l w := by
  induction l with
  | nil => simp [ends,total]
  | cons e l ih =>
    have hi := ih (fun x hx => hw x (mem_cons_of_mem _ hx))
    have ha := q.off _ _ _ (bound e.1).1 (bound e.1).2
      (bound e.2).1 (bound e.2).2 (hw e (by simp))
    rw [ends,total_cons,total_cons,total_cons]
    grind

omit [DecidableEq V] in
theorem sum_on (q : Rule d U r K C f) (l : Edges V) (a : V → Int)
    (w : V × V → Int) (bound : ∀ v, d ≤ a v ∧ a v ≤ U)
    (hw : ∀ e ∈ l, (a e.1 + a e.2)*w e = 2*K) :
    4*K*C*(l.length:Int) ≤
      r*(C*total l w + K*total (ends l) (fun v => (a v-1)*f (a v))) := by
  induction l with
  | nil => simp [ends,total]
  | cons e l ih =>
    have hi := ih (fun x hx => hw x (mem_cons_of_mem _ hx))
    have ha := q.on _ _ _ (bound e.1).1 (bound e.1).2
      (bound e.2).1 (bound e.2).2 (hw e (by simp))
    rw [ends,total_cons,total_cons,total_cons,length_cons,Int.natCast_add]
    grind

theorem double_count (M R : Edges V) (h : (ends M).Nodup)
    (g : V → Int) (pos : ∀ v, 0 ≤ g v) :
    total (ends M) (fun v => (deg M R v - 1)*g v) ≤ total (ends R) g := by
  have he : (ends M).map (fun v => (deg M R v - 1)*g v) =
      (ends M).map (fun v => ((ends R).count v : Int)*g v) := by
    apply map_inj_left.mpr
    intro v hv
    simp only [deg,count_one h hv,Int.ofNat_one]
    grind
  unfold total
  rw [he]
  exact pay_at_most _ h _ g pos

theorem matching_rule (q : Rule d U r K C f) (hk : 0 < K)
    (M R : Edges V) (h : (ends M).Nodup) (w : V × V → Int)
    (hw : Weight M R K w) (bound : ∀ v, d ≤ deg M R v ∧ deg M R v ≤ U) :
    4*K*(M.length:Int) ≤ r*(total M w + total R w) := by
  have h1 := sum_on q M _ w bound (fun e he => hw e (mem_append_left _ he))
  have h2 := sum_off q R _ w bound (fun e he => hw e (mem_append_right _ he))
  have h3 := double_count M R h (fun v => f (deg M R v))
    (fun v => q.ok _ (bound v).1 (bound v).2)
  have h4 := Int.le_trans (Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt hk)) h2
  have h5 := Int.mul_le_mul_of_nonneg_left h4 (Int.le_of_lt q.sign)
  apply Int.le_of_mul_le_mul_left _ q.scale
  grind

theorem degree_spread (M R : Edges V) (h : (ends M).Nodup) (w : V × V → Int)
    (hk : 0 < K) (hw : Weight M R K w) (hd : 1 ≤ d) (b : Int) (hb : 4 ≤ b)
    (bound : ∀ v, d ≤ deg M R v ∧ deg M R v ≤ d+b*b) :
    4*K*(M.length:Int) ≤ (b+8)*(total M w + total R w) := by
  obtain ⟨_,_,q⟩ := obtain_rule d b K hd hb hk
  exact matching_rule q hk M R h w hw bound

end Spread

/-! ## Complete bipartite graphs with private leaves -/

namespace Spread

open List

inductive Vertex (X Y : Type) where
  | left : X → Vertex X Y
  | leaf : X → Vertex X Y
  | hub : Y → Vertex X Y
  deriving DecidableEq

open Vertex

variable {X Y V : Type}

def fan (B : List Y) (x : X) : Edges (Vertex X Y) :=
  (left x,leaf x) :: B.map (fun y => (left x,hub y))

def exampleEdges (A : List X) (B : List Y) := A.flatMap (fan B)

theorem ends_append (s t : Edges V) : ends (s++t) = ends s ++ ends t := by
  induction s with
  | nil => rfl
  | cons e s ih => simp [ends,ih]

theorem ends_perm {s t : Edges V} (p : s.Perm t) : (ends s).Perm (ends t) := by
  have eq : ∀ l : Edges V, ends l=l.flatMap (fun e => [e.1,e.2]) := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih => simp [ends,ih]
  rw [eq s,eq t]
  exact p.flatMap_right _

theorem total_perm {s t : List V} (p : s.Perm t) (w : V → Int) :
    total s w = total t w := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ ih ig => exact ih.trans ig

theorem total_append (s t : List V) (w : V → Int) :
    total (s++t) w = total s w + total t w := by
  induction s with
  | nil => simp [total]
  | cons e s ih => rw [cons_append,total_cons,total_cons,ih];omega

theorem member_ends (v : V) (l : Edges V) :
    v ∈ ends l ↔ ∃ e ∈ l, e.1=v ∨ e.2=v := by
  induction l with
  | nil => simp [ends]
  | cons e l ih =>
    rw [ends,mem_cons,mem_cons,ih]
    constructor
    · rintro (h|h|⟨z,hz,he⟩)
      · exact ⟨e,by simp,Or.inl h.symm⟩
      · exact ⟨e,by simp,Or.inr h.symm⟩
      · exact ⟨z,mem_cons_of_mem _ hz,he⟩
    · rintro ⟨z,hz,he⟩
      rcases mem_cons.mp hz with eq|hm
      · subst z;grind
      · exact Or.inr (Or.inr ⟨z,hm,he⟩)

theorem member_example (A : List X) (B : List Y) (e : Vertex X Y × Vertex X Y) :
    e ∈ exampleEdges A B ↔ ∃ x ∈ A, e=(left x,leaf x) ∨
      ∃ y ∈ B, e=(left x,hub y) := by
  simp [exampleEdges,fan,eq_comm]

theorem forced (A : List X) (B : List Y) (M R : Edges (Vertex X Y))
    (perm : (M++R).Perm (exampleEdges A B))
    (maximal : ∀ e ∈ R, e.1 ∈ ends M ∨ e.2 ∈ ends M) (x : X) (hx : x ∈ A) :
    left x ∈ M.map Prod.fst := by
  have he : (left x,leaf x) ∈ M++R := perm.mem_iff.mpr
    ((member_example A B _).mpr ⟨x,hx,Or.inl rfl⟩)
  have ha : ∀ v ∈ ends M, v=left x ∨ v=leaf x → left x ∈ M.map Prod.fst := by
    intro v hv h
    obtain ⟨e,hm,hd⟩ := (member_ends v M).mp hv
    obtain ⟨z,_,hcase⟩ := (member_example A B e).mp
      (perm.mem_iff.mp (mem_append_left _ hm))
    refine mem_map.mpr ⟨e,hm,?_⟩
    rcases hcase with rfl|⟨y,_,rfl⟩ <;> grind
  rcases mem_append.mp he with hm|hr
  · exact mem_map.mpr ⟨_,hm,rfl⟩
  · rcases maximal _ hr with h|h
    · exact ha _ h (Or.inl rfl)
    · exact ha _ h (Or.inr rfl)

theorem length_le {l u : List V} (hn : l.Nodup) (h : ∀ x ∈ l, x ∈ u) :
    l.length ≤ u.length := by
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    obtain ⟨p,q,rfl⟩ := mem_iff_append.mp (h x (by simp))
    obtain ⟨hx,hl⟩ := nodup_cons.mp hn
    have b : ∀ y ∈ l, y ∈ p ++ q := by
      intro y hy
      have hy' := h y (mem_cons_of_mem _ hy)
      have hne : y ≠ x := by intro e;subst y;exact hx hy
      simpa [hne] using hy'
    have := ih hl b
    simp only [length_append,length_cons] at *
    omega

theorem inj_list {l : List X} (hl : l.Nodup) {f : X → V}
    (h : ∀ x y, f x=f y → x=y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := nodup_cons.mp hl
    refine nodup_cons.mpr ⟨?_,ih hl⟩
    intro e
    obtain ⟨y,hy,eq⟩ := mem_map.mp e
    exact hx (h y x eq ▸ hy)

theorem first_distinct (M : Edges V) (h : (ends M).Nodup) :
    (M.map Prod.fst).Nodup := by
  induction M with
  | nil => simp
  | cons e M ih =>
    rw [ends,nodup_cons,nodup_cons] at h
    refine nodup_cons.mpr ⟨?_,ih h.2.2⟩
    intro hh
    obtain ⟨z,hz,eq⟩ := mem_map.mp hh
    exact h.1 (mem_cons_of_mem _ ((member_ends _ _).mpr ⟨z,hz,Or.inl eq⟩))

theorem exact_size (A : List X) (B : List Y) (M R : Edges (Vertex X Y))
    (ha : A.Nodup) (perm : (M++R).Perm (exampleEdges A B))
    (h : (ends M).Nodup) (maximal : ∀ e ∈ R, e.1 ∈ ends M ∨ e.2 ∈ ends M) :
    M.length=A.length := by
  let f : X → Vertex X Y := left
  have hin : ∀ v ∈ A.map f, v ∈ M.map Prod.fst := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    exact forced A B M R perm maximal x hx
  have hout : ∀ v ∈ M.map Prod.fst, v ∈ A.map f := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_map.mp hv
    obtain ⟨x,hx,hcase⟩ := (member_example A B e).mp
      (perm.mem_iff.mp (mem_append_left _ he))
    refine mem_map.mpr ⟨x,hx,?_⟩
    rcases hcase with rfl|⟨_,_,rfl⟩ <;> rfl
  have h1 := length_le (inj_list ha (f:=f) (by intro x y e;exact left.inj e)) hin
  have h2 := length_le (first_distinct M h) hout
  simp only [length_map] at h1 h2
  omega

end Spread

/-! ## The three degree classes -/

namespace Spread

open List Vertex
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def spokes (B : List Y) (x : X) : Edges (Vertex X Y) :=
  B.map (fun y => (left x,hub y))

theorem spoke_counts (B : List Y) (x z : X) (y : Y) :
    (ends (spokes B x)).count (left z) = (if x=z then B.length else 0) ∧
    (ends (spokes B x)).count (leaf z) = 0 ∧
    (ends (spokes B x)).count (hub y) = B.count y := by
  induction B with
  | nil => simp [spokes,ends]
  | cons t B ih =>
    obtain ⟨i,j,k⟩ := ih
    have hs : spokes (t::B) x = (left x,hub t) :: spokes B x := rfl
    rw [hs]
    simp only [ends,count_cons,i,j,k]
    by_cases e : x=z <;> by_cases g : t=y <;> simp [e,g]

theorem family_counts (A : List X) (B : List Y) (z : X) (y : Y) :
    (ends (exampleEdges A B)).count (left z) = A.count z * (B.length+1) ∧
    (ends (exampleEdges A B)).count (leaf z) = A.count z ∧
    (ends (exampleEdges A B)).count (hub y) = A.length * B.count y := by
  induction A with
  | nil => simp [exampleEdges,ends]
  | cons x A ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨i,j,k⟩ := spoke_counts B x z y
    have hs : exampleEdges (x::A) B = ((left x,leaf x) :: spokes B x) ++
        exampleEdges A B := by simp [exampleEdges,fan,spokes]
    rw [hs,ends_append]
    simp only [ends,count_append,count_cons,a,b,c,i,j,k,length_cons,Nat.add_mul]
    by_cases e : x=z <;> simp [e] <;> omega

theorem family_degrees (A : List X) (B : List Y) (M R : Edges (Vertex X Y))
    (ha : A.Nodup) (hb : B.Nodup) (perm : (M++R).Perm (exampleEdges A B))
    {x : X} {y : Y} (hx : x ∈ A) (hy : y ∈ B) :
    deg M R (left x) = (B.length:Int)+1 ∧ deg M R (leaf x) = 1 ∧
    deg M R (hub y) = (A.length:Int) := by
  have h : ∀ v, deg M R v = ((ends (exampleEdges A B)).count v:Int) := by
    intro v
    rw [← (ends_perm perm).count_eq v,ends_append,count_append,Int.natCast_add]
    rfl
  obtain ⟨i,j,k⟩ := family_counts A B x y
  simp only [h,i,j,k,count_one ha hx,count_one hb hy,Nat.one_mul,Nat.mul_one,
    Int.natCast_add,Int.natCast_one,and_self]

end Spread

/-! ## Lower bound for all maximal matchings in the example -/

namespace Spread

open List Vertex
variable {X Y V : Type}

theorem edge_bound (x t w K : Int) (hx : 0 < x) (ht : t ≤ x)
    (hk : 0 < K) (hw : x*w=2*K) : t*w ≤ 2*K := by
  have h : 0 ≤ w := by
    apply Int.le_of_mul_le_mul_left _ hx
    rw [Int.mul_zero,hw]
    omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ht h) (Int.le_of_eq hw)

theorem sum_bound (l : List V) (w : V → Int) (m c : Int)
    (h : ∀ e ∈ l, m*w e ≤ c) : m*total l w ≤ c*(l.length:Int) := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    have he := h e (by simp)
    have hi := ih (fun z hz => h z (mem_cons_of_mem _ hz))
    rw [total_cons,length_cons,Int.natCast_add]
    grind

variable [DecidableEq X] [DecidableEq Y]

theorem fan_bound (A : List X) (B : List Y) (M R : Edges (Vertex X Y))
    (ha : A.Nodup) (hb : B.Nodup) (perm : (M++R).Perm (exampleEdges A B))
    (K : Int) (hk : 0 < K) (w : Vertex X Y × Vertex X Y → Int) (hw : Weight M R K w)
    (m : Int) (hm : m = B.length) (hp : 0 < m) (hs : m*m ≤ A.length)
    (x : X) (hx : x ∈ A) : m*total (fan B x) w ≤ 4*K := by
  have hnon : ∃ y, y ∈ B := by
    cases B with
    | nil => simp at hm;omega
    | cons y l => exact ⟨y,by simp⟩
  obtain ⟨y,hy⟩ := hnon
  have he := hw (left x,leaf x)
    (perm.mem_iff.mpr ((member_example _ _ _).mpr ⟨x,hx,Or.inl rfl⟩))
  obtain ⟨h1,h2,_⟩ := family_degrees A B M R ha hb perm hx hy
  simp only [h1,h2,← hm] at he
  have hl := edge_bound _ m _ _ (by omega) (by omega) hk he
  have hu : ∀ e ∈ spokes B x, m*m*w e ≤ 2*K := by
    intro e h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    have ht := hw (left x,hub z)
      (perm.mem_iff.mpr ((member_example _ _ _).mpr ⟨x,hx,Or.inr ⟨z,hz,rfl⟩⟩))
    have hh := (family_degrees A B M R ha hb perm hx hz).2.2
    simp only [h1,hh,← hm] at ht
    exact edge_bound _ _ _ _ (by omega) (by omega) hk ht
  have hs' := sum_bound _ _ _ _ hu
  have hlen : ((spokes B x).length:Int)=m := by simp [spokes,hm]
  rw [hlen,Int.mul_assoc,Int.mul_comm (2*K) m] at hs'
  have hsp := Int.le_of_mul_le_mul_left hs' hp
  change m*total ((left x,leaf x)::spokes B x) w ≤ _
  rw [total_cons,Int.mul_add]
  omega

theorem lower (A : List X) (B : List Y) (M R : Edges (Vertex X Y))
    (ha : A.Nodup) (hb : B.Nodup) (perm : (M++R).Perm (exampleEdges A B))
    (h : (ends M).Nodup) (maximal : ∀ e ∈ R, e.1 ∈ ends M ∨ e.2 ∈ ends M)
    (K : Int) (hk : 0 < K) (w : Vertex X Y × Vertex X Y → Int) (hw : Weight M R K w)
    (m : Int) (hm : m = B.length) (hp : 0 < m) (hs : m*m ≤ A.length) :
    m*(total M w + total R w) ≤ 4*K*(M.length:Int) := by
  have hsize := exact_size A B M R ha perm h maximal
  have hl := sum_bound A (fun x => total (fan B x) w) m (4*K)
    (fan_bound A B M R ha hb perm K hk w hw m hm hp hs)
  have he : ∀ l : List X, total (exampleEdges l B) w =
      total l (fun x => total (fan B x) w) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      change total (fan B x ++ exampleEdges l B) w = _
      rw [total_append,ih,total_cons]
  rw [← total_append,total_perm perm,he,hsize]
  exact hl

end Spread

/-! ## Existence of integer weights and a maximal matching -/

namespace Spread
open List Vertex

theorem clear_units {V : Type} [DecidableEq V] (l : List V) (a : V → Int)
    (ha : ∀ v ∈ l, 0 < a v) :
    ∃ K : Int, ∃ w : V → Int, 0 < K ∧ ∀ v ∈ l, a v * w v = 2*K := by
  induction l with
  | nil => exact ⟨1,fun _ => 0,by decide,by simp⟩
  | cons x l ih =>
    obtain ⟨K,w,hk,hw⟩ := ih (fun v h => ha v (mem_cons_of_mem _ h))
    refine ⟨a x*K,fun v => if v=x then 2*K else a x*w v,
      Int.mul_pos (ha x (by simp)) hk,?_⟩
    intro v hv
    change a v * (if v=x then 2*K else a x*w v) = _
    by_cases e : v=x
    · rw [if_pos e,e];grind
    · rw [if_neg e]
      have eq := hw v ((mem_cons.mp hv).resolve_left e)
      rw [Int.mul_left_comm,eq]
      grind

theorem weight_exists {V : Type} [DecidableEq V] (M R : Edges V)
    (h : ∀ v, 1 ≤ deg M R v) :
    ∃ K w, 0 < K ∧ Weight M R K w := by
  apply clear_units (M++R) (fun e => deg M R e.1 + deg M R e.2)
  intro e _
  have := h e.1
  have := h e.2
  omega

variable {X Y : Type}

def pendant (A : List X) (Y : Type) : Edges (Vertex X Y) :=
  A.map (fun x => (left x,leaf x))

def core (A : List X) (B : List Y) : Edges (Vertex X Y) := A.flatMap (spokes B)

theorem pendant_ends (A : List X) (Y : Type) (v : Vertex X Y) :
    v ∈ ends (pendant A Y) ↔ ∃ x ∈ A, left x=v ∨ leaf x=v := by
  rw [member_ends]
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,mem_map.mpr ⟨x,hx,rfl⟩,h⟩

theorem pendant_matching (A : List X) (Y : Type) (ha : A.Nodup) :
    (ends (pendant A Y)).Nodup := by
  induction A with
  | nil => simp [pendant,ends]
  | cons x A ih =>
    obtain ⟨hx,hl⟩ := nodup_cons.mp ha
    change (left x :: leaf x :: ends (pendant A Y)).Nodup
    rw [nodup_cons,nodup_cons,mem_cons,pendant_ends,pendant_ends]
    have := ih hl
    grind

theorem pendant_maximal (A : List X) (B : List Y) :
    ∀ e ∈ core A B, e.1 ∈ ends (pendant A Y) ∨ e.2 ∈ ends (pendant A Y) := by
  intro e he
  obtain ⟨x,hx,h⟩ := mem_flatMap.mp he
  obtain ⟨y,_,rfl⟩ := mem_map.mp h
  exact Or.inl ((pendant_ends A Y _).mpr ⟨x,hx,Or.inl rfl⟩)

theorem pendant_perm (A : List X) (B : List Y) :
    (pendant A Y ++ core A B).Perm (exampleEdges A B) := by
  induction A with
  | nil => exact Perm.nil
  | cons x A ih =>
    change ((left x,leaf x)::(pendant A Y ++ (spokes B x ++ core A B))).Perm
      ((left x,leaf x)::(spokes B x ++ exampleEdges A B))
    apply Perm.cons
    rw [← append_assoc]
    apply Perm.trans (perm_append_comm.append_right _)
    rw [append_assoc]
    exact ih.append_left _

end Spread

/-! ## Finite families of prescribed sizes -/

namespace Spread

open List Vertex

theorem distinct_range (n : Nat) : (finRange n).Nodup := by
  apply pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [getElem_finRange,getElem_finRange]
  intro e
  have h : i=j := congrArg Fin.val e
  omega

theorem in_range {n : Nat} (v : Fin n) : v ∈ finRange n := by
  have h : v.val < (finRange n).length := by simp
  have hv : (finRange n)[v.val] = v := by rw [getElem_finRange];rfl
  exact hv ▸ getElem_mem h

abbrev Family (q m : Nat) := Vertex (Fin q) (Fin m)

def model (q m : Nat) := exampleEdges (finRange q) (finRange m)

def Maximal {V : Type} (M R : Edges V) :=
  (ends M).Nodup ∧ ∀ e ∈ R, e.1 ∈ ends M ∨ e.2 ∈ ends M

theorem attained (q m : Nat) :
    ∃ M R, (M++R).Perm (model q m) ∧ Maximal M R :=
  ⟨_,_,pendant_perm _ _,pendant_matching _ _ (distinct_range _),pendant_maximal _ _⟩

theorem model_range (q m : Nat) (hm : 1 ≤ m) (hq : m+1 ≤ q)
    (M R : Edges (Family q m)) (perm : (M++R).Perm (model q m)) :
    (∀ v, 1 ≤ deg M R v ∧ deg M R v ≤ (q:Int)) ∧
    (∃ v, deg M R v = 1) ∧ (∃ v, deg M R v = (q:Int)) := by
  let x : Fin q := ⟨0,by omega⟩
  let y : Fin m := ⟨0,by omega⟩
  have hd : ∀ i : Fin q, ∀ j : Fin m, deg M R (left i) = (m:Int)+1 ∧
      deg M R (leaf i) = 1 ∧ deg M R (hub j) = (q:Int) := by
    intro i j
    simpa only [length_finRange] using
      family_degrees _ _ M R (distinct_range _) (distinct_range _) perm (in_range i) (in_range j)
  refine ⟨?_,⟨leaf x,(hd x y).2.1⟩,⟨hub y,(hd x y).2.2⟩⟩
  intro v
  cases v with
  | left z => rw [(hd z y).1];omega
  | leaf z => rw [(hd z y).2.1];omega
  | hub z => rw [(hd x z).2.2];omega

theorem extremal (q m : Nat) (hm : 1 ≤ m) (hq : m+1 ≤ q) (hs : (m:Int)*m ≤ q)
    (M R : Edges (Family q m)) (perm : (M++R).Perm (model q m)) (h : Maximal M R) :
    M.length=q ∧ (∃ K w, 0 < K ∧ Weight M R K w) ∧
    ∀ K w, 0 < K → Weight M R K w →
      (m:Int)*(total M w + total R w) ≤ 4*K*(M.length:Int) := by
  have ha := distinct_range q
  have hb := distinct_range m
  have hdeg := (model_range q m hm hq M R perm).1
  refine ⟨?_,weight_exists _ _ (fun v => (hdeg v).1),?_⟩
  · simpa only [length_finRange] using exact_size _ _ M R ha perm h.1 h.2
  · intro K w hk hw
    exact lower _ _ M R ha hb perm h.1 h.2 K hk w hw m
      (by rw [length_finRange]) (by omega) (by rw [length_finRange];exact hs)

end Spread

/-! ## Simplicity and connectivity of the examples -/

namespace Spread

open List Vertex
variable {V X Y : Type}

def Simple (l : Edges V) := l.Nodup ∧
  ∀ e ∈ l, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ l

def Adj (l : Edges V) (v w : V) := (v,w) ∈ l ∨ (w,v) ∈ l

inductive Path (l : Edges V) : V → V → Prop where
  | same (v : V) : Path l v v
  | step {v w : V} : Adj l v w → Path l v w
  | join {v w z : V} : Path l v w → Path l w z → Path l v z

def Connected (l : Edges V) := ∀ v w, Path l v w

theorem reverse {l : Edges V} {v w : V} (h : Path l v w) : Path l w v := by
  induction h with
  | same => exact Path.same _
  | step e => exact Path.step (Or.symm e)
  | join _ _ ih hi => exact Path.join hi ih

theorem fan_distinct (B : List Y) (hb : B.Nodup) (x : X) : (fan B x).Nodup := by
  unfold fan
  refine nodup_cons.mpr ⟨?_,inj_list hb ?_⟩
  · simp
  · intro y z e
    exact hub.inj (Prod.mk.inj e).2

theorem distinct_example (A : List X) (B : List Y) (ha : A.Nodup) (hb : B.Nodup) :
    (exampleEdges A B).Nodup := by
  induction A with
  | nil => simp [exampleEdges]
  | cons x A ih =>
    obtain ⟨hx,hl⟩ := nodup_cons.mp ha
    change (fan B x ++ exampleEdges A B).Nodup
    refine nodup_append.mpr ⟨fan_distinct B hb x,ih hl,?_⟩
    intro e he t ht eq
    subst t
    have hleft : e.1=left x := by
      rcases mem_cons.mp he with hh|hh
      · rw [hh]
      · obtain ⟨y,_,rfl⟩ := mem_map.mp hh
        rfl
    obtain ⟨z,hz,h⟩ := (member_example A B _).mp ht
    have eq : z=x := by
      rcases h with rfl|⟨y,_,rfl⟩ <;> exact left.inj hleft
    exact hx (eq ▸ hz)

theorem model_simple (q m : Nat) : Simple (model q m) := by
  refine ⟨distinct_example _ _ (distinct_range _) (distinct_range _),?_⟩
  intro e he
  obtain ⟨x,_,h⟩ := (member_example _ _ _).mp he
  constructor
  · rcases h with rfl|⟨_,_,rfl⟩ <;> simp
  · intro hg
    obtain ⟨z,_,g⟩ := (member_example _ _ _).mp hg
    rcases h with rfl|⟨_,_,rfl⟩ <;> rcases g with g|⟨_,_,g⟩ <;> cases g

theorem model_connected (q m : Nat) (hq : 0 < q) (hm : 0 < m) :
    Connected (model q m) := by
  let x : Fin q := ⟨0,hq⟩
  let y : Fin m := ⟨0,hm⟩
  have link : ∀ i : Fin q, ∀ j : Fin m, Path (model q m) (left i) (hub j) :=
    fun i j => Path.step (Or.inl ((member_example _ _ _).mpr
      ⟨i,in_range i,Or.inr ⟨j,in_range j,rfl⟩⟩))
  have reach : ∀ v, Path (model q m) v (hub y) := by
    intro v
    cases v with
    | left i => exact link i y
    | hub j => exact Path.join (reverse (link x j)) (link x y)
    | leaf i =>
      exact Path.join (Path.step (Or.inr ((member_example _ _ _).mpr
        ⟨i,in_range i,Or.inl rfl⟩))) (link i y)
  exact fun v w => Path.join (reach v) (reverse (reach w))

end Spread

/-! ## Bounds for an unordered edge set with one representative per edge -/

namespace Spread

open List
variable {V : Type}

def MatchingSize (l : Edges V) (n : Nat) :=
  ∃ M R, (M++R).Perm l ∧ (ends M).Nodup ∧ M.length=n

def MaximalSize (l : Edges V) (n : Nat) :=
  ∃ M R, (M++R).Perm l ∧ Maximal M R ∧ M.length=n

def Saturation (l : Edges V) (n : Nat) :=
  MaximalSize l n ∧ ∀ j, MaximalSize l j → n ≤ j

theorem matching_size {l : Edges V} {n : Nat} (h : Saturation l n) :
    MatchingSize l n := by
  obtain ⟨M,R,hp,hm,hn⟩ := h.1
  exact ⟨M,R,hp,hm.1,hn⟩

theorem model_saturation (q m : Nat) : Saturation (model q m) q := by
  have size : ∀ M R, (M++R).Perm (model q m) → Maximal M R → M.length=q := by
    intro M R hp hm
    simpa only [length_finRange] using exact_size _ _ M R (distinct_range _) hp hm.1 hm.2
  obtain ⟨M,R,hp,hm⟩ := attained q m
  refine ⟨⟨M,R,hp,hm,size M R hp hm⟩,?_⟩
  rintro j ⟨N,S,hn,hs,rfl⟩
  exact Nat.le_of_eq (size _ _ hn hs).symm

variable [DecidableEq V]

def degree (l : Edges V) (v : V) : Int := ((ends l).count v:Int)

/-- H/K is the harmonic index of the fixed edge list l. -/
def Harmonic (l : Edges V) (K H : Int) :=
  0 < K ∧ ∃ w : V × V → Int,
    (∀ e ∈ l, (degree l e.1 + degree l e.2)*w e=2*K) ∧ H=total l w

def RangeExact (l : Edges V) (d U : Int) :=
  (∀ v, d ≤ degree l v ∧ degree l v ≤ U) ∧
    (∃ v, degree l v=d) ∧ (∃ v, degree l v=U)

theorem degree_perm {M R l : Edges V} (hp : (M++R).Perm l) (v : V) :
    deg M R v = degree l v := by
  rw [degree,← (ends_perm hp).count_eq,ends_append,count_append,Int.natCast_add]
  rfl

theorem harmonic_exists (l : Edges V) (hd : ∀ v, 1 ≤ degree l v) :
    ∃ K H, Harmonic l K H := by
  have ha : ∀ e ∈ l, 0 < degree l e.1 + degree l e.2 := by
    intro e _
    have := hd e.1
    have := hd e.2
    omega
  obtain ⟨K,w,hk,hw⟩ := clear_units _ _ ha
  exact ⟨K,_,hk,w,hw,rfl⟩

theorem decompose {M R l : Edges V} (hp : (M++R).Perm l) {K H : Int}
    (hh : Harmonic l K H) : ∃ w, Weight M R K w ∧ H=total M w + total R w := by
  obtain ⟨_,w,hw,rfl⟩ := hh
  refine ⟨w,?_,?_⟩
  · intro e he
    rw [degree_perm hp,degree_perm hp]
    exact hw e (hp.mem_iff.mp he)
  · rw [← total_perm hp,total_append]

theorem upper {l : Edges V} {n : Nat} (hn : MatchingSize l n)
    {K H : Int} (hh : Harmonic l K H) {d U : Int} (hr : RangeExact l d U)
    (hd : 1 ≤ d) (b : Int) (hb : 4 ≤ b) (hs : U-d ≤ b*b) :
    4*K*(n:Int) ≤ (b+8)*H := by
  obtain ⟨M,R,hp,hm,rfl⟩ := hn
  obtain ⟨w,hw,rfl⟩ := decompose hp hh
  apply degree_spread M R hm w hh.1 hw hd b hb
  intro v
  rw [degree_perm hp]
  obtain ⟨hl,hu⟩ := hr.1 v
  omega

theorem saturation_upper {l : Edges V} {n : Nat} (hn : Saturation l n)
    {K H : Int} (hh : Harmonic l K H) {d U : Int} (hr : RangeExact l d U)
    (hd : 1 ≤ d) (b : Int) (hb : 4 ≤ b) (hs : U-d ≤ b*b) :
    4*K*(n:Int) ≤ (b+8)*H := upper (matching_size hn) hh hr hd b hb hs

theorem family_range (q m : Nat) (hm : 1 ≤ m) (hq : m+1 ≤ q) :
    RangeExact (model q m) 1 q := by
  obtain ⟨M,R,hp,_⟩ := attained q m
  have h := model_range q m hm hq M R hp
  unfold RangeExact
  simpa only [degree_perm hp] using h

theorem family_lower (q m : Nat) (hm : 1 ≤ m) (hq : m+1 ≤ q) (hs : (m:Int)*m ≤ q)
    {K H : Int} (hh : Harmonic (model q m) K H) : (m:Int)*H ≤ 4*K*(q:Int) := by
  obtain ⟨M,R,hp,hmx⟩ := attained q m
  obtain ⟨w,hw,he⟩ := decompose hp hh
  obtain ⟨hsz,_,hl⟩ := extremal q m hm hq hs M R hp hmx
  have hh' := hl K w hh.1 hw
  rw [hsz,← he] at hh'
  exact hh'

theorem square_family (m : Nat) (hm : 4 ≤ m) :
    let q := m*m+1
    let l := model q m
    Simple l ∧ Connected l ∧ RangeExact l 1 ((m:Int)*m+1) ∧ Saturation l q ∧
      (∃ K H, Harmonic l K H) ∧
      ∀ K H, Harmonic l K H → (m:Int)*H ≤ 4*K*(q:Int) ∧ 4*K*(q:Int) ≤ (m+8:Int)*H := by
  let q := m*m+1
  have hq : m+1 ≤ q := by
    have he := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    rw [Nat.mul_one] at he
    unfold q;omega
  have he : (q:Int) = (m:Int)*m+1 := by simp [q]
  have hr := family_range q m (by omega) hq
  have hz := model_saturation q m
  refine ⟨model_simple q m,model_connected q m (by omega) (by omega),?_,hz,
    harmonic_exists _ (fun v => (hr.1 v).1),?_⟩
  · rw [← he]
    exact hr
  · intro K H hh
    exact ⟨family_lower q m (by omega) hq (by omega) hh,
      saturation_upper hz hh hr (by decide) m (by omega) (by omega)⟩

end Spread

/-! ## Optimal leading coefficient and independence of units -/

namespace Spread

/-- The slope 1/4 in front of the square root cannot be improved by accepting
an arbitrary constant term. Here a/d is the candidate slope and c/d the offset.
The example can be taken above any lower bound on the square root. -/
theorem optimal (a c d : Int) (hd : 0 < d) (ha : 4*a < d) (N : Nat) :
    ∃ m : Nat, N ≤ m ∧
      let q := m*m+1
      let l := model q m
      Simple l ∧ Connected l ∧ RangeExact l 1 ((m:Int)*m+1) ∧ Saturation l q ∧
        ∃ K H, Harmonic l K H ∧ 0 < H ∧ (a*m+c)*H < d*K*(q:Int) := by
  let m := N + (4*c).toNat + 4
  let q := m*m+1
  have hm : 4 ≤ m := by unfold m;omega
  have he : 4*c < (m:Int) := by unfold m;omega
  obtain ⟨hs,hconn,hr,hsat,⟨K,H,hh⟩,hl⟩ := square_family m hm
  obtain ⟨lowB,highB⟩ := hl K H hh
  have hk := hh.1
  have hq : 0 < (q:Int) := by unfold q;omega
  have hpos : 0 < 4*K*(q:Int) := Int.mul_pos (by omega) hq
  change 4*K*(q:Int) ≤ ((m:Int)+8)*H at highB
  change (m:Int)*H ≤ 4*K*(q:Int) at lowB
  have hH : 0 < H := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0 ≤ (m:Int)+8 by omega)
    rw [Int.mul_zero]
    omega
  refine ⟨m,by unfold m;omega,hs,hconn,hr,hsat,K,H,hh,hH,?_⟩
  have h1 := Int.mul_nonneg (show 0 ≤ d-4*a-1 by omega) (show 0 ≤ (m:Int) by omega)
  have h2 : 0 < d*m - 4*(a*m+c) := by grind
  have h3 := Int.mul_pos h2 hH
  have h4 := Int.mul_le_mul_of_nonneg_left lowB (Int.le_of_lt hd)
  change (a*m+c)*H < d*K*(q:Int)
  grind

/-- The integer units encode a single rational number independent of the common
denominator. This comparison does not require unique edge weights off the graph. -/
theorem unique_ratio {V : Type} [DecidableEq V] {l : Edges V}
    (h : ∀ v, 1 ≤ degree l v) {K H J T : Int}
    (a : Harmonic l K H) (b : Harmonic l J T) : J*H = K*T := by
  obtain ⟨_,w,hw,rfl⟩ := a
  obtain ⟨_,v,hv,rfl⟩ := b
  have he : ∀ e ∈ l, J*w e = K*v e := by
    intro e hm
    let s := degree l e.1 + degree l e.2
    have hs : 0 < s := by
      have := h e.1
      have := h e.2
      unfold s
      omega
    have hx : s*(J*w e) = s*(K*v e) := by
      rw [Int.mul_left_comm s J,Int.mul_left_comm s K]
      unfold s
      rw [hw e hm,hv e hm]
      grind
    exact Int.le_antisymm (Int.le_of_mul_le_mul_left (Int.le_of_eq hx) hs)
      (Int.le_of_mul_le_mul_left (Int.le_of_eq hx.symm) hs)
  clear hw hv h
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    have hi := ih (fun z hz => he z (List.mem_cons_of_mem _ hz))
    rw [total_cons,total_cons,Int.mul_add,Int.mul_add,he e (by simp),hi]

end Spread

/-! ## Inspection -/

#print Spread.degree
#print Spread.Simple
#print Spread.Adj
#print Spread.Connected
#print Spread.MatchingSize
#print Spread.MaximalSize
#print Spread.Saturation
#print Spread.Harmonic
#print Spread.RangeExact
#print Spread.model
#print Spread.exampleEdges
#print Spread.fan
#check Spread.outside
#check Spread.pair
#check Spread.obtain_rule
#check Spread.double_count
#check Spread.degree_spread
#check Spread.exact_size
#check Spread.model_simple
#check Spread.model_connected
#check Spread.model_range
#check Spread.harmonic_exists
#check Spread.unique_ratio
#check Spread.upper
#check Spread.saturation_upper
#check Spread.model_saturation
#check Spread.family_lower
#check Spread.square_family
#check Spread.optimal
#print axioms Spread.square
#print axioms Spread.outside
#print axioms Spread.small
#print axioms Spread.large
#print axioms Spread.both
#print axioms Spread.pair
#print axioms Spread.rescale
#print axioms Spread.low
#print axioms Spread.high
#print axioms Spread.obtain_rule
#print axioms Spread.total_cons
#print axioms Spread.count_one
#print axioms Spread.add_unit
#print axioms Spread.pay_at_most
#print axioms Spread.sum_off
#print axioms Spread.sum_on
#print axioms Spread.double_count
#print axioms Spread.matching_rule
#print axioms Spread.degree_spread
#print axioms Spread.ends_append
#print axioms Spread.ends_perm
#print axioms Spread.total_perm
#print axioms Spread.total_append
#print axioms Spread.member_ends
#print axioms Spread.member_example
#print axioms Spread.forced
#print axioms Spread.length_le
#print axioms Spread.inj_list
#print axioms Spread.first_distinct
#print axioms Spread.exact_size
#print axioms Spread.spoke_counts
#print axioms Spread.family_counts
#print axioms Spread.family_degrees
#print axioms Spread.edge_bound
#print axioms Spread.sum_bound
#print axioms Spread.fan_bound
#print axioms Spread.lower
#print axioms Spread.clear_units
#print axioms Spread.weight_exists
#print axioms Spread.pendant_ends
#print axioms Spread.pendant_matching
#print axioms Spread.pendant_maximal
#print axioms Spread.pendant_perm
#print axioms Spread.distinct_range
#print axioms Spread.in_range
#print axioms Spread.attained
#print axioms Spread.model_range
#print axioms Spread.extremal
#print axioms Spread.reverse
#print axioms Spread.fan_distinct
#print axioms Spread.distinct_example
#print axioms Spread.model_simple
#print axioms Spread.model_connected
#print axioms Spread.matching_size
#print axioms Spread.model_saturation
#print axioms Spread.degree_perm
#print axioms Spread.harmonic_exists
#print axioms Spread.decompose
#print axioms Spread.upper
#print axioms Spread.saturation_upper
#print axioms Spread.family_range
#print axioms Spread.family_lower
#print axioms Spread.square_family
#print axioms Spread.optimal
#print axioms Spread.unique_ratio
