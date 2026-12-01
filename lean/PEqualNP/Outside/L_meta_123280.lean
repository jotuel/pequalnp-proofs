import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123280
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r

def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b
  else if d = 1 then combine true a b
  else if d = 2 then combine false a (inv b)
  else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ inv v ∈ pool

def supply {R} (pool xs : List (Wire R)) : Prop := ∀ a ∈ xs, Available pool a

def Reach {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),
      Reach roots p bank ∧ Available bank a ∧ Available bank b ∧ c = combine op a b :: bank

theorem Reach.start {R} {roots : List (Wire R)} : Reach roots 0 roots := rfl

theorem Reach.two {R} {roots : List (Wire R)} {p bank a b} (op : Bool)
    (h : Reach roots p bank) (ha : Available bank a) (hb : Available bank b) :
    Reach roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩

theorem Reach.ind {R} {roots : List (Wire R)} {motive : ∀ p bank, Reach roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach roots p bank) (ha : Available bank a)
      (hb : Available bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs

def Run {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),
      op < 4 ∧ (a :: b :: rest).Perm zs ∧
      Run goal s (comb op a b :: kept ka a (kept kb b rest))

theorem Run.stop {R} {goal : Wire R} : Run goal 0 [goal] := List.Perm.refl _

theorem Run.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run goal s xs) : Run goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h
    exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩

theorem Run.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)}
    (op : Nat) (hd : op < 4) (ka kb : Bool)
    (h : Run goal s (comb op a b :: kept ka a (kept kb b rest))) :
    Run goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩

theorem Run.ind {R} {goal : Wire R} {motive : ∀ s ws, Run goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run goal s xs),
      motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : op < 4) (ka kb : Bool)
      (h : Run goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp [mass]
theorem mass_append {R} (a b : List (Wire R)) : mass (a ++ b) = mass a + mass b := by simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept, mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp [inv]

theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have hiff : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, if_pos h, if_pos (hiff.mpr h)]
  · simp only [cost, if_neg h, if_neg (fun x => h (hiff.mp x))]

theorem avail_inv {R} {bank : List (Wire R)} {a} (h : Available bank a) : Available bank (inv a) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr ((inv_inv' a).symm ▸ h))
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h

theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩

theorem from_constant {R} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available bank a) (hb : Available bank b) :
    Available bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R} {bank v} (w : Wire R) (h : Available bank v) :
    Available (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))

theorem extend_two {R} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach roots p bank)
    (ha : Available bank a) (hb : Available bank b) :
    ∃ q next, Reach roots q next ∧ Available next (combine op a b) ∧
      (∀ v, Available bank v → Available next v) ∧
      q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost, ca, cb, both_constant op ca cb]
    · simp [cost, ca, cb]
    · simp [cost, ca, cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (by simp), fun _ h => available_cons _ h,
      by simp [cost, ca, cb]⟩

theorem op_four {d : Nat} (h : d < 4) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega

theorem comb_prime {R} {bank : List (Wire R)} {d a b} (hd : d < 4)
    (ha : Available bank a) (hb : Available bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available bank x ∧ Available bank y ∧
      cost x = cost a ∧ cost y = cost b := by
  rcases op_four hd with rfl | rfl | rfl | rfl
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv ha, hb, cost_inv a, rfl⟩

theorem extend_comb {R} (roots : List (Wire R)) {p bank a b} (d) (hd : d < 4)
    (hp : Reach roots p bank) (ha : Available bank a) (hb : Available bank b) :
    ∃ q next, Reach roots q next ∧ Available next (comb d a b) ∧
      (∀ v, Available bank v → Available next v) ∧
      q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x = a ∨ x ∈ xs := by cases k <;> simp_all [kept]

theorem contraction {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach roots p bank) (hs : supply bank ws) :
    ∃ q next, Reach roots q next ∧ Available next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (by simp), by simp [mass, cost, nc]⟩
  | perm eq _ ih =>
    have hsub : supply bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb; split_ifs <;> rfl

theorem restrict_run {R S : Type} (rows : S → R) {goal s ws} (h : Run goal s ws) :
    Run (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} (rows : S → R) {goal s ws} (h : Run goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach roots p bank) (hs : supply bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach roots q bs → Available bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons, List.length_cons, cost, if_pos ha, ih (fun x hx => hc x (by simp [hx]))]
    omega

def isNot (g : Gate) : Bool := match g.op with | .not => true | _ => false

def evalWire {R} (w : List (Wire R)) (g : Gate) : Wire R :=
  fun r => g.op.eval (g.inputs.map fun i => (w.getD i (fun _ => false)) r)

def execWires {R} (gs : List Gate) (w : List (Wire R)) : List (Wire R) :=
  gs.foldl (fun l g => l ++ [evalWire l g]) w

theorem execWires_at {R} (gs : List Gate) (w : List (Wire R)) (r : R) :
    (execWires gs w).map (fun f => f r) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (fun f => f r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execWires gs (w ++ [evalWire w g])).map _ = _
    rw [ih]
    simp only [List.foldl_cons, List.map_append, List.map_singleton]
    congr 2; congr 1; unfold evalWire; congr 1
    apply List.map_congr_left; intro i _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? <;> rfl

theorem avail_getD {R} {bank w : List (Wire R)} (hs : supply bank w) (i : Nat) :
    Available bank (w.getD i (fun _ => false)) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rfl⟩)
  | some f => exact hs f (List.mem_of_getElem? h)

theorem circuit_reach {R} (roots : List (Wire R)) (gs : List Gate) (w : List (Wire R))
    (p : Nat) (bank : List (Wire R))
    (legal : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (hr : Reach roots p bank) (hs : supply bank w) :
    ∃ q next, q ≤ p + gs.countP (fun g => !isNot g) ∧ Reach roots q next ∧ supply next (execWires gs w) := by
  induction gs generalizing w p bank with
  | nil => exact ⟨p, bank, by simp, hr, hs⟩
  | cons g gs ih =>
    obtain ⟨ho, hl⟩ := legal g (by simp)
    have hstep : ∃ p' bank', p' ≤ p + (if isNot g then 0 else 1) ∧
        Reach roots p' bank' ∧ supply bank' (w ++ [evalWire w g]) := by
      have addAvail {v : Wire R} (hv : Available bank v) :
          ∃ p' bank', p' ≤ p + (if isNot g then 0 else 1) ∧ Reach roots p' bank' ∧ supply bank' (w ++ [v]) :=
        ⟨p, bank, by omega, hr, fun a ha => by rcases List.mem_append.mp ha with h | h; exact hs a h; exact List.mem_singleton.mp h ▸ hv⟩
      obtain ⟨op, l⟩ := g
      rcases ho with rfl | rfl | rfl
      · cases l with
        | nil => exact addAvail (Or.inr (Or.inl ⟨true, by funext r; simp [evalWire, GateOp.eval]⟩))
        | cons i l =>
          cases l with
          | nil =>
            have eq : evalWire w ⟨.and, [i]⟩ = w.getD i (fun _ => false) := by
              funext r; simp [evalWire, GateOp.eval]
            rw [eq]; exact addAvail (avail_getD hs i)
          | cons j l =>
            cases l with
            | cons _ _ => simp at hl
            | nil =>
              have eq : evalWire w ⟨.and, [i, j]⟩ = combine false (w.getD i (fun _ => false)) (w.getD j (fun _ => false)) := by
                funext r; simp [evalWire, GateOp.eval, combine]
              rw [eq]
              refine ⟨p + 1, _, by simp [isNot], Reach.two false hr (avail_getD hs i) (avail_getD hs j), ?_⟩
              intro a ha; rcases List.mem_append.mp ha with h | h
              · exact available_cons _ (hs a h)
              · rw [List.mem_singleton.mp h]; exact Or.inl (by simp)
      · cases l with
        | nil => exact addAvail (Or.inr (Or.inl ⟨false, by funext r; simp [evalWire, GateOp.eval]⟩))
        | cons i l =>
          cases l with
          | nil =>
            have eq : evalWire w ⟨.or, [i]⟩ = w.getD i (fun _ => false) := by
              funext r; simp [evalWire, GateOp.eval]
            rw [eq]; exact addAvail (avail_getD hs i)
          | cons j l =>
            cases l with
            | cons _ _ => simp at hl
            | nil =>
              have eq : evalWire w ⟨.or, [i, j]⟩ = combine true (w.getD i (fun _ => false)) (w.getD j (fun _ => false)) := by
                funext r; simp [evalWire, GateOp.eval, combine]
              rw [eq]
              refine ⟨p + 1, _, by simp [isNot], Reach.two true hr (avail_getD hs i) (avail_getD hs j), ?_⟩
              intro a ha; rcases List.mem_append.mp ha with h | h
              · exact available_cons _ (hs a h)
              · rw [List.mem_singleton.mp h]; exact Or.inl (by simp)
      · cases l with
        | nil => exact addAvail (Or.inr (Or.inl ⟨true, by funext r; simp [evalWire, GateOp.eval]⟩))
        | cons i l =>
          have eq : evalWire w ⟨.not, i :: l⟩ = inv (w.getD i (fun _ => false)) := by
            funext r; simp [evalWire, GateOp.eval, inv]
          rw [eq]; exact addAvail (avail_inv (avail_getD hs i))
    obtain ⟨p', bank', hp', hr', hs'⟩ := hstep
    obtain ⟨q, next, hq, hreq, hsup⟩ := ih (w ++ [evalWire w g]) p' bank' (fun a ha => legal a (by simp [ha])) hr' hs'
    refine ⟨q, next, ?_, hreq, hsup⟩
    rw [List.countP_cons]; cases hn : isNot g <;> simp [hn] at hp' ⊢ <;> omega

section BitVecEngine
variable {N : Nat} [NeZero N]

def zeroBV : BitVec N := 0
def oneBV : BitVec N := BitVec.allOnes N
def negBV (a : BitVec N) : BitVec N := ~~~a
def binBV (d : Nat) (a b : BitVec N) : BitVec N :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def properBV (a : BitVec N) : Prop := a ≠ zeroBV ∧ a ≠ oneBV
def flipOp (d : Nat) := if d = 2 then 3 else if d = 3 then 2 else d
def bitBV (i : Fin N) (a : BitVec N) : Bool := a.getLsbD i.val

theorem bitBV_zero (i : Fin N) : bitBV i (zeroBV (N := N)) = false := by simp [bitBV, zeroBV]
theorem bitBV_one (i : Fin N) : bitBV i (oneBV (N := N)) = true := by
  unfold bitBV oneBV; rw [BitVec.getLsbD_allOnes]; simp
theorem bitBV_neg (i : Fin N) (a : BitVec N) : bitBV i (negBV a) = !(bitBV i a) := by
  simp [bitBV, negBV, i.isLt]
theorem bitBV_bin (i : Fin N) (d : Nat) (a b : BitVec N) :
    bitBV i (binBV d a b) =
      (if d = 0 then bitBV i a && bitBV i b else if d = 1 then bitBV i a || bitBV i b else
       if d = 2 then bitBV i a && !(bitBV i b) else !(bitBV i a) && bitBV i b) := by
  unfold binBV; split_ifs <;> simp [bitBV, i.isLt]
theorem bitBV_ext {a b : BitVec N} (h : ∀ i : Fin N, bitBV i a = bitBV i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩

theorem binBV_flip {d : Nat} (h : d < 4) (a b : BitVec N) :
    binBV d a b = binBV (flipOp d) b a := by
  rcases op_four h with rfl | rfl | rfl | rfl <;> simp [binBV, flipOp, BitVec.and_comm, BitVec.or_comm]
theorem flipOp_lt {d : Nat} (h : d < 4) : flipOp d < 4 := by
  rcases op_four h with rfl | rfl | rfl | rfl <;> decide

def nrmBV (a : BitVec N) : BitVec N := if a.getLsbD 0 then negBV a else a
theorem nrmBV_bit0 (a : BitVec N) : (nrmBV a).getLsbD 0 = false := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  cases h : a.getLsbD 0 <;>
    simp only [nrmBV, negBV, h, Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_not, hpos, decide_true, Bool.true_and, Bool.not_true]
theorem nrmBV_id {a : BitVec N} (h : a.getLsbD 0 = false) : nrmBV a = a := by simp [nrmBV, h]
theorem nrmBV_neg (a : BitVec N) : nrmBV (negBV a) = nrmBV a := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  cases h : a.getLsbD 0 <;>
    simp only [nrmBV, negBV, h, Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_not, hpos, decide_true, Bool.true_and, Bool.not_true, Bool.not_false, BitVec.not_not]
theorem properBV_neg {a : BitVec N} (h : properBV (negBV a)) : properBV a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by simp [negBV, zeroBV, oneBV])
  · rintro rfl; exact h.1 (by simp [negBV, zeroBV, oneBV])
theorem properBV_nrm {a : BitVec N} (h : properBV (nrmBV a)) : properBV a := by
  unfold nrmBV at h
  split at h
  · exact properBV_neg h
  · exact h
theorem nrmBV_ne_one (a : BitVec N) : nrmBV a ≠ oneBV := by
  intro h; have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := nrmBV_bit0 a; rw [h] at h1; simp [oneBV, hpos] at h1

def primeBV (d : Bool) (a b : BitVec N) : BitVec N := if d then a ||| b else a &&& b
theorem bitBV_prime (i : Fin N) (d : Bool) (a b : BitVec N) :
    bitBV i (primeBV d a b) = (if d then bitBV i a || bitBV i b else bitBV i a && bitBV i b) := by
  cases d <;> simp [primeBV, bitBV]

theorem nrmBV_prime (d : Bool) (a b : BitVec N) :
    ∃ e, e < 4 ∧ nrmBV (primeBV d a b) = binBV e (nrmBV a) (nrmBV b) := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨if d then (if a.getLsbD 0 then (if b.getLsbD 0 then 0 else 2) else (if b.getLsbD 0 then 3 else 1))
    else (if a.getLsbD 0 then (if b.getLsbD 0 then 1 else 3) else (if b.getLsbD 0 then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bitBV_ext; intro i
    cases d <;> cases ha : a.getLsbD 0 <;> cases hb : b.getLsbD 0 <;>
      simp only [nrmBV, primeBV, binBV, negBV, bitBV, ha, hb, BitVec.getLsbD_and, BitVec.getLsbD_or,
        BitVec.getLsbD_not, i.isLt, hpos, decide_true, Bool.true_and, Bool.false_and, Bool.and_true,
        Bool.and_false, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, ite_true, ite_false, show (3 : Nat) ≠ 2 by decide,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.one_ne_zero] <;>
      cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> rfl

def LiveBV (target : BitVec N) : Nat → Finset (BitVec N) → Prop
  | 0, S => S = {target} ∧ properBV target
  | k + 1, S => ∃ (U : Finset (BitVec N)) (a b : BitVec N) (d : Nat),
      d < 4 ∧ S = insert a (insert b U) ∧ properBV a ∧ properBV b ∧ a ≠ b ∧
      binBV d a b ∉ insert a (insert b U) ∧ LiveBV target k (insert (binBV d a b) U)

theorem LiveBV.stop {target : BitVec N} (hp : properBV target) : LiveBV target 0 {target} := ⟨rfl, hp⟩
theorem LiveBV.binary {target : BitVec N} {k : Nat} {U : Finset (BitVec N)} {a b : BitVec N} {d : Nat}
    (hd : d < 4) (ha : properBV a) (hb : properBV b) (hab : a ≠ b)
    (hfresh : binBV d a b ∉ insert a (insert b U)) (tail : LiveBV target k (insert (binBV d a b) U)) :
    LiveBV target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩

theorem LiveBV.ind {target : BitVec N} {motive : ∀ (k : Nat) (S : Finset (BitVec N)), LiveBV target k S → Prop}
    (stop : ∀ (hp : properBV target), motive 0 {target} (LiveBV.stop hp))
    (binary : ∀ {k : Nat} {U : Finset (BitVec N)} {a b : BitVec N} {d : Nat} (hd : d < 4)
      (ha : properBV a) (hb : properBV b) (hab : a ≠ b)
      (hfresh : binBV d a b ∉ insert a (insert b U)) (tail : LiveBV target k (insert (binBV d a b) U)),
      motive k (insert (binBV d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (LiveBV.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset (BitVec N)} (h : LiveBV target k S) : motive k S h := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, hp⟩ := h; exact stop hp
  | succ k ih => obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h; exact binary hd ha hb hab hf tail (ih tail)

theorem liveBV_proper {target : BitVec N} {k S} (h : LiveBV target k S) : ∀ a ∈ S, properBV a := by
  induction h using LiveBV.ind with
  | stop hp => simpa using hp
  | binary _ ha hb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveBV_size {target : BitVec N} {k S} (h : LiveBV target k S) : S.card ≤ k + 1 := by
  induction h using LiveBV.ind with
  | stop _ => simp
  | @binary k U a b d _ _ _ _ hf _ ih =>
    have hu : binBV d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def representedBV (w : List (BitVec N)) (v : BitVec N) : Prop := v ∈ w ∨ ¬properBV v
def ReprBV (w : List (BitVec N)) (v : BitVec N) : Prop := representedBV w (nrmBV v)
def witnessBV (w : List (BitVec N)) (z : BitVec N) : Prop :=
  ∃ d a b, d < 4 ∧ a ∈ w ∧ b ∈ w ∧ properBV a ∧ properBV b ∧ a ≠ b ∧ z = binBV d a b

private lemma binBV_laws (a : BitVec N) :
    binBV 0 a oneBV = a ∧ binBV 1 a zeroBV = a ∧
    binBV 0 a zeroBV = zeroBV ∧ binBV 1 a oneBV = oneBV ∧
    binBV 0 a a = a ∧ binBV 1 a a = a ∧ binBV 2 a a = zeroBV ∧ binBV 3 a a = zeroBV ∧
    binBV 2 a zeroBV = a ∧ binBV 3 zeroBV a = a ∧ binBV 2 zeroBV a = zeroBV ∧ binBV 3 a zeroBV = zeroBV ∧
    binBV 0 zeroBV a = zeroBV ∧ binBV 1 zeroBV a = a ∧
    binBV 0 oneBV a = a ∧ binBV 1 oneBV a = oneBV := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bitBV_ext <;> intro i <;>
    simp [bitBV_bin, bitBV_zero, bitBV_one]

private lemma operandBV_cases {w : List (BitVec N)} {a : BitVec N} (h : representedBV w a) :
    a = zeroBV ∨ a = oneBV ∨ a ∈ w ∧ properBV a := by
  by_cases hz : a = zeroBV; · exact Or.inl hz
  by_cases ho : a = oneBV; · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

private lemma binBV_rep {w : List (BitVec N)} {a b : BitVec N} (d : Nat) (hd : d < 4)
    (ha : representedBV w a) (hb : representedBV w b) (no : a ≠ oneBV ∧ b ≠ oneBV) :
    representedBV w (binBV d a b) ∨ witnessBV w (binBV d a b) := by
  have rz : representedBV w zeroBV := Or.inr (fun h => h.1 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := binBV_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := binBV_laws b
  by_cases he : a = b
  · subst b; left
    rcases op_four hd with rfl | rfl | rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operandBV_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases op_four hd with rfl | rfl | rfl | rfl
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · exact absurd rfl no.1
  rcases operandBV_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases op_four hd with rfl | rfl | rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · exact absurd rfl no.2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩

theorem primeBV_rep {w : List (BitVec N)} {a b : BitVec N} (d : Bool)
    (ha : ReprBV w a) (hb : ReprBV w b) :
    ReprBV w (primeBV d a b) ∨ witnessBV w (nrmBV (primeBV d a b)) := by
  obtain ⟨e, he, eq⟩ := nrmBV_prime d a b
  unfold ReprBV; rw [eq]
  exact binBV_rep e he ha hb ⟨nrmBV_ne_one a, nrmBV_ne_one b⟩

theorem reprBV_const {w : List (BitVec N)} {v : BitVec N} (h : v = zeroBV ∨ v = oneBV) : ReprBV w v := by
  refine Or.inr fun hp => ?_
  have := properBV_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl

private lemma pullBV_gate {target : BitVec N} {w : List (BitVec N)} {z : BitVec N} {k S c}
    (h : LiveBV target k S) (hz : representedBV w z ∨ (c = 1 ∧ witnessBV w z))
    (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ LiveBV target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha; rcases (by simpa using sub a ha : a ∈ w ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveBV_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (binBV d a b)
        have ht : LiveBV target k (insert (binBV d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hmv⟩ := Finset.mem_erase.mp hv; simpa [hne] using sub v hmv
        have hf : binBV d a b ∉ insert a (insert b U) := by
          intro hh; rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, LiveBV.binary hd pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha; have hn : a ≠ z := fun hh => hm (hh ▸ ha); simpa [hn] using sub a ha

def observeBV (a : BitVec N) : Wire (Fin N) := fun r => bitBV r a
def tableBV (f : Wire (Fin N)) : BitVec N :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem bitBV_table (f : Wire (Fin N)) (r : Fin N) : bitBV r (tableBV f) = f r := by
  simp only [bitBV, tableBV, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [r.isLt]
theorem tableBV_observe (v : BitVec N) : tableBV (observeBV v) = v :=
  bitBV_ext fun r => bitBV_table (observeBV v) r
theorem observeBV_table (f : Wire (Fin N)) : observeBV (tableBV f) = f :=
  funext fun r => bitBV_table f r
theorem obsBV_neg (a : BitVec N) : observeBV (negBV a) = inv (observeBV a) :=
  funext fun r => bitBV_neg r a
theorem obsBV_bin (d : Nat) (a b : BitVec N) : observeBV (binBV d a b) = comb d (observeBV a) (observeBV b) := by
  funext r; simp only [observeBV, bitBV_bin, comb]; split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α) (hn : l.Nodup) (ha : a ∉ l) :
    (kept k a l).Nodup := by cases k <;> simp [kept, hn, ha]
theorem kept_fin {α : Type} [DecidableEq α] (k : Bool) (a : α) (l : List α) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem list_runBV {T : BitVec N} {k S} (h : LiveBV T k S) (v : List (BitVec N))
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run (observeBV T) k (v.map observeBV) := by
  classical
  induction h using LiveBV.ind generalizing v with
  | stop _ =>
    have eq : [T].Perm v := List.perm_of_nodup_nodup_toFinset_eq (by simp) hv (by simpa [eqv])
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd _ _ hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid, kept, h, hab, ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j = a <;>
        by_cases bj : j = b <;> simp_all [ka, kb]
    have hf : binBV d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (binBV d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by simp [ht])
    change Run _ _ ((binBV d a b :: kept ka a (kept kb b rest)).map observeBV) at progress
    rw [List.map_cons, map_kept, map_kept, obsBV_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) hv
      ext j; by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem tableBV_inv (f : Wire (Fin N)) : tableBV (inv f) = negBV (tableBV f) := by
  rw [← tableBV_observe (negBV (tableBV f)), obsBV_neg, observeBV_table]
theorem tableBV_prime (d : Bool) (f g : Wire (Fin N)) :
    tableBV (combine d f g) = primeBV d (tableBV f) (tableBV g) := by
  apply bitBV_ext; intro r; rw [bitBV_table, bitBV_prime, bitBV_table, bitBV_table]; cases d <;> rfl

theorem availableBV_rep {bank : List (Wire (Fin N))} {a} (h : Available bank a) :
    ReprBV ((bank.map tableBV).map nrmBV) (tableBV a) := by
  rcases h with hm | ⟨b, rfl⟩ | hm
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply reprBV_const; cases b
    · exact Or.inl (bitBV_ext fun i => (bitBV_table _ i).trans (bitBV_zero i).symm)
    · exact Or.inr (bitBV_ext fun i => (bitBV_table _ i).trans (bitBV_one i).symm)
  · refine Or.inl ?_; rw [← nrmBV_neg, ← tableBV_inv a]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reachBV_live_sub {roots : List (Wire (Fin N))} {p bank}
    (h : Reach roots p bank) {T k S} (run : LiveBV T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map tableBV).map nrmBV) :
    ∃ l V, l ≤ p + k ∧ LiveBV T l V ∧ ∀ a ∈ V, a ∈ (roots.map tableBV).map nrmBV := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, tableBV_prime] at sub
    have rep := primeBV_rep d (availableBV_rep ha) (availableBV_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pullBV_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩

def plainWordBV (a : BitVec N) : Bool := !(a.getLsbD 0)
theorem nrmBV_map {w : List (BitVec N)} (h : w.all plainWordBV = true) : w.map nrmBV = w := by
  have e : w.map nrmBV = w.map id := List.map_congr_left fun a ha =>
    nrmBV_id (by simpa [plainWordBV] using List.all_eq_true.mp h a ha)
  rw [e, List.map_id]

theorem reachBV_live {roots : List (BitVec N)} {p bank T}
    (hp : properBV T) (nT : plainWordBV T = true) (nR : roots.all plainWordBV = true)
    (h : Reach (roots.map observeBV) p bank) (hit : Available bank (observeBV T)) :
    ∃ k S, k ≤ p ∧ LiveBV T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableBV_rep hit
  rw [tableBV_observe] at hm
  unfold ReprBV at hm
  rw [nrmBV_id (by simpa [plainWordBV] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reachBV_live_sub h (LiveBV.stop hp) (by simpa using mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observeBV).map tableBV = roots := by
    simp [List.map_map, Function.comp_def, tableBV_observe]
  rw [e, nrmBV_map nR] at hs
  exact hs

theorem liveBV_row_diff {T : BitVec N} {k S} (h : LiveBV T k S) {r s : Fin N}
    (diff : bitBV r T ≠ bitBV s T) : ∃ a ∈ S, bitBV r a ≠ bitBV s a := by
  induction h using LiveBV.ind with
  | stop _ => exact ⟨_, by simp, diff⟩
  | @binary k U a b d _ _ _ _ _ _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bitBV r a = bitBV s a
      · refine ⟨b, by simp, fun beq => hd (by rw [bitBV_bin, bitBV_bin, aeq, beq])⟩
      · exact ⟨a, by simp, aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩

theorem rawBV_required {T : BitVec N} {k S} (h : LiveBV T k S) (roots : List (BitVec N)) (a : BitVec N)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Fin N) (diff : bitBV r T ≠ bitBV s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bitBV r v = bitBV s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveBV_row_diff h diff
  by_cases veq : v = a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def LowerBV (roots : List (BitVec N)) (T : BitVec N) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map observeBV) p bank → Available bank (observeBV T) → L ≤ p

def ImpossibleBV (T : BitVec N) (cap : Nat) (S : Finset (BitVec N)) : Prop :=
  ∀ k, k ≤ cap → ¬LiveBV T k S

def EssentialBV (T : BitVec N) (roots : List (BitVec N)) (a : BitVec N) : Prop :=
  ∃ r s : Fin N, bitBV r T ≠ bitBV s T ∧ ∀ v ∈ roots, v ≠ a → bitBV r v = bitBV s v

theorem lowerBV_impossible {roots : List (BitVec N)} {T : BitVec N} {L : Nat}
    (hp : properBV T) (nT : plainWordBV T = true) (nR : roots.all plainWordBV = true)
    (essential : ∀ a ∈ roots, EssentialBV T roots a)
    (noRun : ImpossibleBV T L roots.toFinset) : LowerBV roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reachBV_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact rawBV_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observeBV_proper {v : BitVec N} (hv : properBV v) : ¬Constant (observeBV v) := by
  rintro ⟨b, h⟩
  have hr : representedBV ([] : List (BitVec N)) v := by
    cases b
    · exact Or.inr fun hp => hp.1 (bitBV_ext fun i => (congrFun h i).trans (bitBV_zero i).symm)
    · exact Or.inr fun hp => hp.2 (bitBV_ext fun i => (congrFun h i).trans (bitBV_one i).symm)
  exact (hr.resolve_left (by simp)) hv

end BitVecEngine

theorem lowerBV_slice {N M : Nat} [NeZero N] [NeZero M]
    {roots : List (BitVec N)} {other : List (BitVec M)} {T : BitVec N} {G : BitVec M}
    (pT : properBV T) (nT : plainWordBV T = true) (nR : roots.all plainWordBV = true) (pG : properBV G)
    (r : Fin M → Fin N) (eq : restrictRows r (observeBV T) = observeBV G)
    (covered : ∀ a ∈ roots, Available (other.map observeBV) (restrictRows r (observeBV a)))
    (singles : Finset (BitVec N)) (necessary : ∀ a ∈ singles, EssentialBV T roots a)
    (constant : ∀ a ∈ singles, Constant (restrictRows r (observeBV a)))
    (L : Nat) (prior : LowerBV other G L) : LowerBV roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k, S, hk, run, sub⟩ := reachBV_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs; obtain ⟨i, j, hd, hiso⟩ := necessary a hs
    exact rawBV_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb he => ?_⟩
    subst b; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset = S := by ext a; simp [front, Finset.union_sdiff_of_subset subS]
  have run' := list_runBV run front nd fe
  have supp : supply (other.map observeBV) ((front.map observeBV).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hm
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (eq ▸ observeBV_proper pG) Reach.start supp (L := L) (eq ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observeBV).map (restrictRows r)) := by
    simp only [front, List.map_append, mass_append]
    let xs := (singles.toList.map observeBV).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hm
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs, List.length_map, Finset.length_toList] at sz
    change singles.card ≤ mass xs + _; rw [sz]; omega
  omega

abbrev Sig := BitVec 64
abbrev Row := Fin 64

def x0 : Sig := 0xaaaaaaaaaaaaaaaa#64
def x1 : Sig := 0xcccccccccccccccc#64
def x2 : Sig := 0xf0f0f0f0f0f0f0f0#64
def x3 : Sig := 0xff00ff00ff00ff00#64
def x4 : Sig := 0xffff0000ffff0000#64
def x5 : Sig := 0xffffffff00000000#64
def allVars6 : List Sig := [x0, x1, x2, x3, x4, x5]

def rawOf (vmask : Nat) : List Sig :=
  ([0, 1, 2, 3, 4, 5] : List Nat).filterMap fun i =>
    if vmask.testBit i then some (allVars6.getD i 0) else none

theorem rawOf_nodup (m : Nat) : (rawOf m).Nodup := by
  unfold rawOf
  have h : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (([0, 1, 2, 3, 4, 5] : List Nat).filterMap fun i =>
        if (match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5)
        then some (allVars6.getD i 0) else none).Nodup := by decide +kernel
  exact h (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4) (m.testBit 5)

def rename6 (f : Row → Row) (a : Sig) : Sig := tableBV fun r => bitBV (f r) a
theorem bit6_rename (f : Row → Row) (a : Sig) (r : Row) : bitBV r (rename6 f a) = bitBV (f r) a :=
  bitBV_table _ _
theorem observe6_rename (f : Row → Row) (a : Sig) : observeBV (rename6 f a) = restrictRows f (observeBV a) := by
  funext r; exact bit6_rename f a r
theorem rename6_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename6 f (binBV d a b) = binBV d (rename6 f a) (rename6 f b) := by
  apply bitBV_ext; intro r; simp only [bit6_rename, bitBV_bin]
theorem rename6_const (f : Row → Row) : rename6 f zeroBV = zeroBV ∧ rename6 f oneBV = oneBV := by
  constructor <;> apply bitBV_ext <;> intro r
  · exact (bit6_rename f zeroBV r).trans ((bitBV_zero _).trans (bitBV_zero r).symm)
  · exact (bit6_rename f oneBV r).trans ((bitBV_one _).trans (bitBV_one r).symm)
theorem rename6_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename6 f) := by
  intro a b h; apply bitBV_ext; intro j
  obtain ⟨r, hr⟩ := onto j
  have he := congrArg (bitBV r) h
  rw [bit6_rename, bit6_rename, hr] at he; exact he

theorem live6_rename {T : Sig} {k S} (h : LiveBV T k S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveBV (rename6 f T) k (S.image (rename6 f)) := by
  have inj := rename6_inj f onto
  obtain ⟨fz, fo⟩ := rename6_const f
  have pp (v : Sig) (p : properBV v) : properBV (rename6 f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveBV.ind with
  | stop hp => simpa using LiveBV.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename6 f (binBV d a b) ∉ (insert a (insert b U)).image (rename6 f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename6_bin] at fresh ih ⊢
    exact LiveBV.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

def rowPerm (p : List Nat) (r : Row) : Row :=
  let v := ([0, 1, 2, 3, 4, 5] : List Nat).foldl
    (fun acc i => if r.val.testBit (p.getD i 0) then acc ||| (1 <<< i) else acc) 0
  ⟨v % 64, Nat.mod_lt _ (by decide)⟩

def sigPerm (p : List Nat) (a : Sig) : Sig := rename6 (rowPerm p) a

def fixRow (z o : Nat) (r : Row) : Row :=
  ⟨((r.val &&& (63 ^^^ (z ||| o))) ||| (o &&& 63)) % 64, Nat.mod_lt _ (by decide)⟩

def subcube6 (z o : Nat) : Sig :=
  tableBV fun r => ((r.val &&& z) == 0) && ((r.val &&& o) == (o &&& 63))

def properB (T : Sig) : Bool := T != zeroBV && T != oneBV
theorem proper_of {T : Sig} (h : properB T = true) : properBV T := by
  simpa only [properB, properBV, Bool.and_eq_true, bne_iff_ne] using h

def Slice (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig),
    (∀ r, bitBV (f r) d = true) ∧
    (∀ a ∈ raw, Available (roots.map observeBV) (restrictRows f (observeBV a))) ∧
    ¬Constant (restrictRows f (observeBV T)) ∧
    LowerBV roots (rename6 f T) L

def masked (d a : Sig) : Sig := a &&& d
def availableB (d : Sig) (pool : List Sig) (a : Sig) : Bool :=
  let m := masked d a
  m == zeroBV || m == d || (pool.map (masked d)).any (fun v => v == m) ||
    (let c := masked d (negBV a); (pool.map (masked d)).any (fun v => v == c))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bitBV (f r) d = true)
    (eq : masked d a = masked d b) : restrictRows f (observeBV a) = restrictRows f (observeBV b) := by
  funext r; have h := congrArg (bitBV (f r)) eq
  change bitBV (f r) a = bitBV (f r) b
  simpa only [bitBV, masked, BitVec.getLsbD_and, show d.getLsbD (f r).val = true from dom r, Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bitBV (f r) d = true)
    (eq : masked d a = zeroBV) : restrictRows f (observeBV a) = fun _ => false := by
  funext r; have h := congrArg (bitBV (f r)) eq
  change bitBV (f r) a = false; rw [bitBV_zero] at h
  simpa only [bitBV, masked, BitVec.getLsbD_and, show d.getLsbD (f r).val = true from dom r, Bool.and_true] using h

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bitBV (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observeBV a) = fun _ => true := by
  funext r; have h := congrArg (bitBV (f r)) eq
  change bitBV (f r) a = true; rw [dom r] at h
  simpa only [bitBV, masked, BitVec.getLsbD_and, show d.getLsbD (f r).val = true from dom r, Bool.and_true] using h

def poolSupply (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) : Prop :=
  ∀ a ∈ pool, Available bank (restrictRows f (observeBV a))

theorem availableB_sound {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bitBV (f r) d = true) (sup : poolSupply f bank pool)
    (h : availableB d pool a = true) : Available bank (restrictRows f (observeBV a)) := by
  simp only [availableB, List.any_map, Function.comp_def, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with ((hz | ho) | ⟨v, hv, he⟩) | ⟨v, hv, he⟩
  · exact Or.inr (Or.inl ⟨false, masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true, masked_one dom ho⟩)
  · exact masked_eq dom he ▸ sup v hv
  · have h := avail_inv (masked_eq dom he ▸ sup v hv)
    rw [obsBV_neg] at h
    have e : inv (restrictRows f (inv (observeBV a))) = restrictRows f (observeBV a) := by
      funext r; simp [inv, restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) : Sig := binBV c.1 c.2.1 c.2.2
def choiceOK (d : Sig) (pool : List Sig) (c : Choice) : Bool :=
  decide (c.1 < 4) && availableB d pool c.2.1 && availableB d pool c.2.2

theorem pay_choice {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bitBV (f r) d = true) (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (c : Choice) (valid : choiceOK d pool c = true) :
    ∃ next, Reach roots (q + 1) next ∧ poolSupply f next (choiceVal c :: pool) := by
  simp only [choiceOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨op, x, y, e, hx, hy, _, _⟩ := comb_prime valid.1.1 (availableB_sound dom hs valid.1.2)
    (availableB_sound dom hs valid.2)
  refine ⟨_, Reach.two op hp hx hy, ?_⟩
  intro a hm; rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal, obsBV_bin, restrict_comb, e]; exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c :: cs => if choiceOK d pool c then makePool d (choiceVal c :: pool) cs else none

theorem makePool_sound {d : Sig} {f : Row → Row} (dom : ∀ r, bitBV (f r) d = true)
    {roots bank q pool} (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (cs : List Choice) {result} (ok : makePool d pool cs = some result) :
    ∃ next, Reach roots (q + cs.length) next ∧ poolSupply f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_, hp, hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok; split at ok
    next h =>
      obtain ⟨next, hr, sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out, hr', sh'⟩ := ih hr sh ok
      exact ⟨out, by simpa [Nat.add_assoc, Nat.add_comm 1] using hr', sh'⟩
    next => contradiction

def isMaskedConst (d a : Sig) : Bool := masked d a == zeroBV || masked d a == d

theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bitBV (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConst d) ≤ mass ((ws.map observeBV).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons, List.map_cons, mass_cons]
    cases h : isMaskedConst d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observeBV a)) := by
        have hh : masked d a = zeroBV ∨ masked d a = d := by
          simpa only [isMaskedConst, Bool.or_eq_true, beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false, masked_zero dom hz⟩
        · exact ⟨true, masked_one dom ho⟩
      simpa [cost, hc, Nat.add_comm] using Nat.succ_le_succ ih

abbrev BoundPool := Sig × Nat × Nat × List Sig

def ValidPool (raw : List Sig) (T : Sig) (c : BoundPool) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bitBV (f r) c.1 = true) ∧ ¬Constant (restrictRows f (observeBV T)) ∧
    LowerBV roots (rename6 f T) c.2.1 ∧
    Reach (roots.map observeBV) c.2.2.1 bank ∧ poolSupply f bank c.2.2.2

theorem build_valid {raw T d lb} (h : Slice raw T d lb) (cs : List Choice) {ws}
    (build : makePool d raw cs = some ws) : ValidPool raw T (d, lb, cs.length, ws) := by
  obtain ⟨f, roots, dom, sup, nc, prior⟩ := h
  obtain ⟨bank, hr, hs⟩ := makePool_sound dom (Reach.start (roots := roots.map observeBV)) sup cs build
  exact ⟨f, roots, bank, dom, nc, prior, by simpa using hr, hs⟩

theorem valid_exclude {raw T c} (valid : ValidPool raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB c.1 c.2.2.2 a = true)
    (buy : if paid then choiceOK c.1 c.2.2.2 choice = true else availableB c.1 c.2.2.2 (choiceVal choice) = true)
    (bound : k + c.2.2.1 + paid.toNat < c.2.1 + (choiceVal choice :: rest).countP (isMaskedConst c.1))
    (nd : (choiceVal choice :: rest).Nodup) :
    ImpossibleBV T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f, roots, bank, dom, nc, lo, hp, hs⟩ := valid
  let ws := choiceVal choice :: rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach (roots.map observeBV) n out)
      (zs : poolSupply f out ws) (le : n = c.2.2.1 + paid.toNat) : False := by
    have covered : supply out ((ws.map observeBV).map (restrictRows f)) := by
      intro v hv; obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm; exact zs _ ha
    have lo' : ∀ q bs, Reach (roots.map observeBV) q bs → Available bs (restrictRows f (observeBV T)) → c.2.1 ≤ q := by
      simpa only [LowerBV, observe6_rename] using lo
    have b := projected_bound f (list_runBV run ws nd rfl) nc reach covered lo'
    have cm := count_constants dom ws
    change k + c.2.2.1 + paid.toNat < c.2.1 + ws.countP (isMaskedConst c.1) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h; rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out, hr, hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h; rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · exact availableB_sound dom (fun v hu => hc v (List.mem_cons_of_mem _ hu)) (known _ hm)

structure CutSpec where
  z : Nat
  o : Nat
  L : Nat
  kind : Nat
  dropZ : Nat
  perm : List Nat
  dom : Sig

def essentialCheck6 (G : Sig) (roots : List Sig) (a : Sig) : Bool :=
  (List.range 64).any fun r =>
    let r1 : Row := ⟨r % 64, Nat.mod_lt _ (by decide)⟩
    (List.range 64).any fun s =>
      let r2 : Row := ⟨s % 64, Nat.mod_lt _ (by decide)⟩
      (bitBV r1 G != bitBV r2 G) && roots.all (fun w => w == a || bitBV r1 w == bitBV r2 w)

theorem essentialCheck6_sound {G : Sig} {roots : List Sig} {a : Sig}
    (h : essentialCheck6 G roots a = true) : EssentialBV G roots a := by
  simp only [essentialCheck6, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨r, _, s, _, hdiff, hiso⟩ := h
  exact ⟨⟨r % 64, _⟩, ⟨s % 64, _⟩, hdiff, fun w hw hne => (hiso w hw).resolve_left hne⟩

def freeWord6 (roots : List Sig) (w : Sig) : Bool :=
  w == zeroBV || w == oneBV || roots.contains w

theorem freeWord6_sound {roots : List Sig} {w : Sig} (h : freeWord6 roots w = true) :
    Available (roots.map observeBV) (observeBV w) := by
  simp only [freeWord6, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false, funext bitBV_zero⟩)
  · exact Or.inr (Or.inl ⟨true, funext bitBV_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

theorem lower6_count {roots : List Sig} {G : Sig} (pG : properBV G)
    (nG : plainWordBV G = true) (nR : roots.all plainWordBV = true)
    (es : List Sig) (nd : es.Nodup) (he : es.all (essentialCheck6 G roots) = true) :
    LowerBV roots G (es.length - 1) := by
  intro p bank hr hit
  obtain ⟨k, S, hk, run, sub⟩ := reachBV_live pG nG nR hr hit
  have le : es.toFinset.card ≤ S.card := by
    apply Finset.card_le_card; intro a ha
    have ha' := List.mem_toFinset.mp ha
    obtain ⟨r, s, hd, iso⟩ := essentialCheck6_sound (List.all_eq_true.mp he a ha')
    exact rawBV_required run roots a sub r s hd iso
  rw [List.toFinset_card_of_nodup nd] at le
  have hsz := liveBV_size run
  omega

def checkCut (vmask : Nat) (T : Sig) (c : CutSpec)
    (baseOf : Nat → List Sig × Sig × Nat) : Bool :=
  let raw := rawOf vmask
  let d := subcube6 c.z c.o
  let f := fixRow c.z c.o
  let G := rename6 f T
  let freeMask := vmask &&& (63 ^^^ (c.z ||| c.o))
  let freeRaw := rawOf freeMask
  let domOk := (List.range 64).all fun r => bitBV (f ⟨r % 64, Nat.mod_lt _ (by decide)⟩) d
  let rawOk := raw.all (fun a => freeWord6 freeRaw (rename6 f a))
  (c.dom == d) && domOk && properB G && rawOk && plainWordBV G && freeRaw.all plainWordBV &&
  (if c.kind == 0 then
     let es := freeRaw.filter (essentialCheck6 G freeRaw)
     decide (c.L ≤ es.length - 1)
   else
     let (bRoots, bT, bL) := baseOf c.kind
     let g : Row → Row := fun r => fixRow c.dropZ 0 (rowPerm c.perm r)
     properB bT &&
     (rename6 g G == bT) &&
     freeRaw.all (fun a => freeWord6 bRoots (rename6 g a)) &&
     decide (c.L ≤ bL))

theorem checkCut_sound {vmask : Nat} {T : Sig} {c : CutSpec}
    {baseOf : Nat → List Sig × Sig × Nat}
    (hb : ∀ k, k ≠ 0 → LowerBV (baseOf k).1 (baseOf k).2.1 (baseOf k).2.2)
    (ok : checkCut vmask T c baseOf = true) :
    Slice (rawOf vmask) T c.dom c.L := by
  unfold checkCut at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hdomEq, domOk⟩, pG⟩, rawOk⟩, nG⟩, nFR⟩, hbody⟩ := ok
  rw [beq_iff_eq.mp hdomEq]
  let f := fixRow c.z c.o
  let G := rename6 f T
  let freeMask := vmask &&& (63 ^^^ (c.z ||| c.o))
  let freeRaw := rawOf freeMask
  have hdom : ∀ r : Row, bitBV (f r) (subcube6 c.z c.o) = true := by
    intro r
    have h := List.all_eq_true.mp domOk r.val (List.mem_range.mpr r.isLt)
    have hmod : (⟨r.val % 64, Nat.mod_lt _ (by decide)⟩ : Row) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    simpa [hmod] using h
  have hraw : ∀ a ∈ rawOf vmask, Available (freeRaw.map observeBV) (restrictRows f (observeBV a)) := by
    intro a ha; rw [← observe6_rename]
    exact freeWord6_sound (List.all_eq_true.mp rawOk a ha)
  have hnc : ¬Constant (restrictRows f (observeBV T)) := by
    rw [← observe6_rename]; exact observeBV_proper (proper_of pG)
  refine ⟨f, freeRaw, hdom, hraw, hnc, ?_⟩
  by_cases hk : c.kind = 0
  · simp only [hk, beq_self_eq_true, ite_true, decide_eq_true_eq] at hbody
    let es := freeRaw.filter (essentialCheck6 G freeRaw)
    have hnd : es.Nodup := (rawOf_nodup freeMask).filter _
    have hes : es.all (essentialCheck6 G freeRaw) = true := by
      apply List.all_eq_true.mpr; intro a ha; exact (List.mem_filter.mp ha).2
    have hlo := lower6_count (proper_of pG) nG nFR es hnd hes
    intro p bank hr ha; exact le_trans hbody (hlo p bank hr ha)
  · have hkn : (c.kind == 0) = false := beq_false_of_ne hk
    simp only [hkn, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    obtain ⟨⟨⟨pbT, hEq⟩, hCov⟩, hLe⟩ := hbody
    let b := baseOf c.kind
    let g : Row → Row := fun r => fixRow c.dropZ 0 (rowPerm c.perm r)
    have hlo := lowerBV_slice (proper_of pG) nG nFR (proper_of pbT) g
      ((observe6_rename g G).symm.trans (congrArg observeBV hEq))
      (fun a ha => by rw [← observe6_rename]; exact freeWord6_sound (List.all_eq_true.mp hCov a ha))
      ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
      b.2.2 (hb c.kind hk)
    simp only [Finset.card_empty, Nat.add_zero] at hlo
    intro p bank hr ha; exact le_trans hLe (hlo p bank hr ha)

inductive BTree (α : Type) where
  | leaf (a : α)
  | node (l r : BTree α)

def BTree.get {α} : BTree α → Nat → α
  | .leaf a, _ => a
  | .node l r, p => if p &&& 1 == 0 then l.get (p >>> 1) else r.get (p >>> 1)

def BTree.all {α} (f : α → Bool) : BTree α → Bool
  | .leaf a => f a
  | .node l r => l.all f && r.all f

theorem BTree.get_all {α} {f : α → Bool} {t : BTree α} (h : t.all f = true) (p : Nat) :
    f (t.get p) = true := by
  induction t generalizing p with
  | leaf a => exact h
  | node l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at h
    unfold BTree.get; split
    · exact ihl h.1 _
    · exact ihr h.2 _

inductive BST where
  | e
  | l (k v : Nat)
  | n (k v : Nat) (l r : BST)

abbrev BE := BST.e
abbrev BL := BST.l
abbrev BN := BST.n

def BST.find : BST → Nat → Option (Nat × Nat)
  | .e, _ => none
  | .l k v, x => if Nat.beq x k then some (v >>> 7, v &&& 127) else none
  | .n k v left right, x =>
    if Nat.beq x k then some (v >>> 7, v &&& 127)
    else if Nat.ble x k then left.find x else right.find x

noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β :=
  Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl

noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x :: xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) :
    forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x :: xs)) = _
    rw [force_eq, ih]; rfl

def zN (op x y : Nat) : Nat :=
  cond (Nat.beq op 0) (Nat.land x y)
    (cond (Nat.beq op 1) (Nat.lor x y)
      (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))

theorem zN_mask (op : Nat) (d a b : Sig) :
    zN op (Nat.land a.toNat d.toNat) (Nat.land b.toNat d.toNat) = Nat.land (binBV op a b).toNat d.toNat := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  rw [tn, tn, tn]; unfold zN
  by_cases h0 : op = 0
  · subst h0; change Nat.land _ _ = _; rw [tn]; congr 1; apply bitBV_ext; intro r
    simp only [binBV, bitBV, ite_true, BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op = 1
  · subst h1; change Nat.lor _ _ = _; rw [tor]; congr 1; apply bitBV_ext; intro r
    simp only [binBV, bitBV, Nat.one_ne_zero, ite_true, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1 = false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op = 2
  · subst h2; change Nat.xor _ (Nat.land _ _) = _; rw [tn, tx]; congr 1; apply bitBV_ext; intro r
    simp only [binBV, bitBV, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_true, ite_false,
      BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, r.isLt, decide_true, Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2 = false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0, e1, e2]; change Nat.xor _ (Nat.land _ _) = _; rw [tn, tx]; congr 1; apply bitBV_ext; intro r
  simp only [binBV, bitBV, h0, h1, h2, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_not, r.isLt, decide_true, Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl

theorem nat_testBit_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i
theorem nat_testBit_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i
theorem nat_testBit_xor (a b i : Nat) : (Nat.xor a b).testBit i = Bool.xor (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (binBV op a b).toNat := by
  have e (v : Sig) : Nat.land v.toNat (oneBV (N := 64)).toNat = v.toNat := by
    change v.toNat &&& (oneBV (N := 64)).toNat = v.toNat
    rw [← BitVec.toNat_and]; congr 1; exact BitVec.and_allOnes
  have := zN_mask op oneBV a b; rwa [e, e, e] at this

theorem zN_testBit (op x y i : Nat) :
    (zN op x y).testBit i =
      (if op = 0 then x.testBit i && y.testBit i
       else if op = 1 then x.testBit i || y.testBit i
       else if op = 2 then x.testBit i && !(y.testBit i)
       else !(x.testBit i) && y.testBit i) := by
  unfold zN
  by_cases h0 : op = 0
  · subst h0; simp [nat_testBit_land]
  by_cases h1 : op = 1
  · subst h1; simp [nat_testBit_lor]
  have e0 : Nat.beq op 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1 = false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op = 2
  · subst h2; simp only [e0, e1, Bool.cond_false, Bool.cond_true, Nat.beq_refl, nat_testBit_xor, nat_testBit_land,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false, ite_true]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  have e2 : Nat.beq op 2 = false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  simp only [e0, e1, e2, Bool.cond_false, nat_testBit_xor, nat_testBit_land, h0, h1, h2, ite_false]
  cases x.testBit i <;> cases y.testBit i <;> rfl

abbrev CovN := Nat × Nat × Nat

def addCovN (z : Nat) (c : CovN) : CovN :=
  (Nat.lor z c.1,
   Nat.lor (Nat.xor z (Nat.land z c.1)) (Nat.xor c.2.1 (Nat.land c.2.1 z)),
   Nat.lor (Nat.land z c.2.1) (Nat.xor c.2.2 (Nat.land c.2.2 z)))

def covOfCols : List Nat → CovN
  | [] => (0, 0, 0)
  | z :: zs => addCovN z (covOfCols zs)

def takeOneN (c : CovN) (a : Nat) : Nat := Nat.xor c.1 (Nat.land c.1 (Nat.land c.2.1 a))
def takeTwoN (c : CovN) (a b : Nat) : Nat :=
  Nat.xor c.1 (Nat.land c.1 (Nat.lor (Nat.land c.2.1 (Nat.lor a b)) (Nat.land c.2.2 (Nat.land a b))))
def restCovN (c : CovN) (a b : Nat) (ka kb : Bool) : Nat :=
  if ka then (if kb then c.1 else takeOneN c b)
  else if kb then takeOneN c a else takeTwoN c a b

theorem addCovN_swap (c : CovN) (a b : Nat) : addCovN a (addCovN b c) = addCovN b (addCovN a c) := by
  refine Prod.ext (Nat.eq_of_testBit_eq fun i => ?_)
    (Prod.ext (Nat.eq_of_testBit_eq fun i => ?_) (Nat.eq_of_testBit_eq fun i => ?_))
  all_goals
    simp only [addCovN, nat_testBit_lor, nat_testBit_land, nat_testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
      cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl

theorem takeOneN_add (c : CovN) (a : Nat) : takeOneN (addCovN a c) a = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeOneN, addCovN, nat_testBit_lor, nat_testBit_land, nat_testBit_xor]
  cases a.testBit i <;> cases c.1.testBit i <;> cases c.2.1.testBit i <;> rfl

theorem takeTwoN_add (c : CovN) (a b : Nat) : takeTwoN (addCovN a (addCovN b c)) a b = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeTwoN, addCovN, nat_testBit_lor, nat_testBit_land, nat_testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
    cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl

theorem covOfCols_perm {l r : List Nat} (h : l.Perm r) : covOfCols l = covOfCols r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCovN a) ih
  | swap a b _ => exact addCovN_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

def orList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor x (orList xs)

theorem covOfCols_fst (l : List Nat) : (covOfCols l).1 = orList l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [covOfCols, addCovN, orList, ih]

theorem orList_testBit (l : List Nat) (i : Nat) :
    (orList l).testBit i = true ↔ ∃ x ∈ l, x.testBit i = true := by
  induction l with
  | nil => simp [orList]
  | cons x xs ih => simp [orList, Nat.testBit_lor, ih]

abbrev DWire := Sig × Nat × Nat
def dcol (w : DWire) : Nat := Nat.xor w.2.1 w.2.2
def dbin (op : Nat) (a b : DWire) : DWire := (binBV op a.1 b.1, zN op a.2.1 b.2.1, zN op a.2.2 b.2.2)

def Faithful (pos neg : List Row) (w : DWire) : Prop :=
  (∀ i : Nat, i < pos.length →
    w.2.1.testBit i = bitBV (pos.getD i ⟨0, by decide⟩) w.1 ∧
    w.2.2.testBit i = bitBV (neg.getD i ⟨0, by decide⟩) w.1) ∧
  w.2.1 < 2 ^ pos.length ∧ w.2.2 < 2 ^ pos.length

theorem zN_lt_pow {W op x y : Nat} (hx : x < 2 ^ W) (hy : y < 2 ^ W) : zN op x y < 2 ^ W := by
  have hi : ∀ i ≥ W, (zN op x y).testBit i = false := by
    intro i hi
    have h1 : x.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
    have h2 : y.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hi))
    rw [zN_testBit, h1, h2]; split_ifs <;> rfl
  by_contra! hge
  have hlt : W ≤ Nat.log2 (zN op x y) := by
    have hp : zN op x y ≠ 0 := by
      have : 0 < 2 ^ W := Nat.pow_pos (by decide)
      omega
    exact (Nat.le_log2 hp).mpr hge
  have htb := Nat.testBit_log2 (show zN op x y ≠ 0 by have : 0 < 2 ^ W := Nat.pow_pos (by decide); omega)
  rw [hi _ hlt] at htb; exact Bool.noConfusion htb

theorem faithful_dbin {pos neg : List Row} {a b : DWire} (op : Nat)
    (ha : Faithful pos neg a) (hb : Faithful pos neg b) : Faithful pos neg (dbin op a b) := by
  refine ⟨fun i hi => ?_, zN_lt_pow ha.2.1 hb.2.1, zN_lt_pow ha.2.2 hb.2.2⟩
  obtain ⟨ha1, ha2⟩ := ha.1 i hi
  obtain ⟨hb1, hb2⟩ := hb.1 i hi
  simp only [dbin, zN_testBit, bitBV_bin, ha1, ha2, hb1, hb2, and_self]

theorem faithful_zero (pos neg : List Row) : Faithful pos neg (zeroBV, 0, 0) :=
  ⟨fun i _ => by simp [bitBV_zero], Nat.pow_pos (by decide), Nat.pow_pos (by decide)⟩

def CritOK (T : Sig) (pos neg : List Row) : Prop :=
  ∀ i : Nat, i < pos.length →
    bitBV (pos.getD i ⟨0, by decide⟩) T ≠ bitBV (neg.getD i ⟨0, by decide⟩) T

def allOnesNat (W : Nat) : Nat := (1 <<< W) - 1

theorem dcol_lt {pos neg : List Row} {w : DWire} (h : Faithful pos neg w) : dcol w < 2 ^ pos.length := by
  have hi : ∀ i ≥ pos.length, (dcol w).testBit i = false := by
    intro i hi
    have h1 : w.2.1.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h.2.1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : w.2.2.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h.2.2 (Nat.pow_le_pow_right (by decide) hi))
    simp [dcol, Nat.testBit_xor, h1, h2]
  by_contra! hge
  have hp : dcol w ≠ 0 := by have : 0 < 2 ^ pos.length := Nat.pow_pos (by decide); omega
  have htb := Nat.testBit_log2 hp
  rw [hi _ ((Nat.le_log2 hp).mpr hge)] at htb; exact Bool.noConfusion htb

theorem orList_lt {W : Nat} {l : List Nat} (hl : ∀ x ∈ l, x < 2 ^ W) : orList l < 2 ^ W := by
  have hi : ∀ i ≥ W, (orList l).testBit i = false := by
    intro i hi; apply Bool.eq_false_iff.mpr; intro ht
    obtain ⟨x, hx, hxt⟩ := (orList_testBit l i).mp ht
    have hf := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hl x hx) (Nat.pow_le_pow_right (by decide) hi))
    rw [hf] at hxt; exact Bool.noConfusion hxt
  by_contra! hge
  have hp : orList l ≠ 0 := by have : 0 < 2 ^ W := Nat.pow_pos (by decide); omega
  have htb := Nat.testBit_log2 hp
  rw [hi _ ((Nat.le_log2 hp).mpr hge)] at htb; exact Bool.noConfusion htb

theorem live6_cover_eq {T : Sig} {k} {ws : List DWire} {pos neg : List Row}
    (hcrit : CritOK T pos neg) (hf : ∀ w ∈ ws, Faithful pos neg w)
    (h : LiveBV T k (ws.map Prod.fst).toFinset) :
    orList (ws.map dcol) = allOnesNat pos.length := by
  have hlt : orList (ws.map dcol) < 2 ^ pos.length :=
    orList_lt fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact dcol_lt (hf w hw)
  apply Nat.eq_of_testBit_eq; intro i
  simp only [allOnesNat, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < pos.length
  · simp only [hi, decide_true]
    obtain ⟨v, hv, hdiff⟩ := liveBV_row_diff h (hcrit i hi)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply (orList_testBit _ i).mpr
    refine ⟨dcol w, List.mem_map_of_mem hw, ?_⟩
    obtain ⟨h1, h2⟩ := (hf w hw).1 i hi
    simp only [dcol, Nat.testBit_xor, h1, h2]
    cases hx : bitBV (pos.getD i ⟨0, by decide⟩) w.1 <;>
      cases hy : bitBV (neg.getD i ⟨0, by decide⟩) w.1 <;> simp_all
  · simp only [hi, decide_false]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))

def delOne {α} [BEq α] (ws : List α) (a : α) (keep : Bool) : List α :=
  if keep then ws else ws.erase a
def delTwo {α} [BEq α] (ws : List α) (a b : α) (ka kb : Bool) : List α :=
  delOne (delOne ws a ka) b kb

theorem delOne_sub {α} [BEq α] [LawfulBEq α] (ws : List α) (a : α) (k : Bool) :
    (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem delTwo_sub {α} [BEq α] [LawfulBEq α] (ws : List α) (a b : α) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)

theorem delTwo_len {α} [BEq α] [LawfulBEq α] (ws : List α) (a b : α) (ka kb : Bool)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;>
    simp [delTwo, delOne, List.length_erase_of_mem ha, List.length_erase_of_mem hb, List.length_erase_of_mem hm]

theorem delTwo_cov {ws : List DWire} {a b : DWire} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    orList ((delTwo ws a b ka kb).map dcol) = restCovN (covOfCols (ws.map dcol)) (dcol a) (dcol b) ka kb := by
  rw [← covOfCols_fst]
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb
  · have hp : ws.Perm (a :: b :: (ws.erase a).erase b) :=
      (List.perm_cons_erase ha).trans (List.Perm.cons _ (List.perm_cons_erase hm))
    change (covOfCols (((ws.erase a).erase b).map dcol)).1 = takeTwoN _ _ _
    rw [covOfCols_perm (hp.map dcol)]; exact (takeTwoN_add _ _ _).symm
  · have hp : ws.Perm (a :: ws.erase a) := List.perm_cons_erase ha
    change (covOfCols ((ws.erase a).map dcol)).1 = takeOneN _ _
    rw [covOfCols_perm (hp.map dcol)]; exact (takeOneN_add _ _).symm
  · have hp : ws.Perm (b :: ws.erase b) := List.perm_cons_erase hb
    change (covOfCols ((ws.erase b).map dcol)).1 = takeOneN _ _
    rw [covOfCols_perm (hp.map dcol)]; exact (takeOneN_add _ _).symm
  · rfl

abbrev NodeData := Nat × Nat × List Nat
def lf (p0 : Nat) (hs : List Nat) : BTree NodeData := .leaf (p0, 0, hs)
def lf2 (p0 p1 : Nat) (hs : List Nat) : BTree NodeData := .leaf (p0, p1, hs)
abbrev nd := @BTree.node NodeData
def mkRows (l : List Nat) : List Row := l.map fun x => ⟨x % 64, Nat.mod_lt _ (by decide)⟩

def unpackH1 (h : Nat) : List (Nat × Nat) :=
  if Nat.beq h 0 then [] else
  let a := ((h &&& 255) - 1, (h >>> 8) &&& 255)
  let h1 := h >>> 16
  if Nat.beq h1 0 then [a] else
  let b := ((h1 &&& 255) - 1, (h1 >>> 8) &&& 255)
  let h2 := h1 >>> 16
  if Nat.beq h2 0 then [a, b] else
  [a, b, ((h2 &&& 255) - 1, (h2 >>> 8) &&& 255)]

def unpackHints (hs : List Nat) : List (Nat × Nat) := hs.flatMap unpackH1

def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w :: ws => if bits &&& 1 == 1 then w :: selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws

theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons _ _ ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons, selectLive, selectLive]
    split
    · rw [List.map_cons, ih]
    · exact ih _

def decodeDBank : Nat → Nat → List DWire → List DWire
  | 0, _, ws => ws
  | n + 1, ops, ws =>
    let a := ws.getD (ops &&& 15) (zeroBV, 0, 0)
    let b := ws.getD ((ops >>> 4) &&& 15) (zeroBV, 0, 0)
    decodeDBank n (ops >>> 10) (ws ++ [dbin ((ops >>> 8) &&& 3) a b])

theorem decodeDBank_faithful {pos neg : List Row} (n ops : Nat) (ws : List DWire)
    (hb : ∀ w ∈ ws, Faithful pos neg w) :
    ∀ w ∈ decodeDBank n ops ws, Faithful pos neg w := by
  have getF {l : List DWire} (hl : ∀ w ∈ l, Faithful pos neg w) (i : Nat) :
      Faithful pos neg (l.getD i (zeroBV, 0, 0)) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : l[i]? with
    | none => exact faithful_zero pos neg
    | some v => exact hl v (List.mem_of_getElem? h)
  induction n generalizing ops ws with
  | zero => exact hb
  | succ n ih =>
    apply ih; intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hb w h
    · obtain rfl := List.mem_singleton.mp h
      exact faithful_dbin _ (getF hb _) (getF hb _)

noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0, _, ws => ws
  | n + 1, ops, ws =>
    force (zN ((ops >>> 8) &&& 3) (ws.getD (ops &&& 15) 0) (ws.getD ((ops >>> 4) &&& 15) 0)) fun z =>
      decodeN n (ops >>> 10) (ws ++ [z])

theorem decodeN_eq (F : Sig → Nat) (F0 : F zeroBV = 0) (Fb : ∀ op a b, F (binBV op a b) = zN op (F a) (F b))
    (n ops : Nat) (ds : List DWire) :
    (decodeDBank n ops ds).map (fun w => F w.1) = decodeN n ops (ds.map fun w => F w.1) := by
  have gd (l : List DWire) (i : Nat) :
      (l.map fun w => F w.1).getD i 0 = F (l.getD i (zeroBV, 0, 0)).1 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i]? with
    | none => exact F0.symm
    | some _ => rfl
  induction n generalizing ops ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN, force_eq, decodeDBank, ih, gd, gd, ← Fb, List.map_append]; rfl

def chosenSteps (bank : List DWire) : Nat → Nat → Nat → List Choice
  | _, _, 0 => []
  | ops, paid, n + 1 =>
    if Nat.beq paid 0 then [] else
    let rest := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then rest else
      ((ops >>> 8) &&& 3, (bank.getD (ops &&& 15) (zeroBV, 0, 0)).1,
        (bank.getD ((ops >>> 4) &&& 15) (zeroBV, 0, 0)).1) :: rest

def kwN (v : Nat) : Nat :=
  let n := v % 134217689
  (n * (n + 971)) % 134217689

noncomputable def anyEq (m : Nat) (l : List Nat) : Bool :=
  List.rec false (fun v _ ih => or (Nat.beq m v) ih) l

theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l = true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l) = true ↔ _
    rw [Bool.or_eq_true, ih, Nat.beq_eq, List.mem_cons]

def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (anyEq (Nat.xor d m) pm)
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)

theorem masked_comp (d x : Sig) : masked d (negBV x) = d ^^^ masked d x := by
  apply bitBV_ext; intro r
  simp only [masked, negBV, bitBV, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    r.isLt, decide_true, Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl

theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a == b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]; exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConst d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zeroBV) := by
    have z0 : (zeroBV (N := 64)).toNat = 0 := by simp [zeroBV]
    rw [← beq_toNat, z0]
  rw [nconst, e, beq_toNat]; rfl
theorem anyEq_masked (x d : Sig) (pool : List Sig) :
    anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v == x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih, nmask_eq, beq_toNat, List.map_cons, List.any_cons, Bool.beq_comm]
theorem navail_eq (d a : Sig) (pool : List Sig) :
    navail d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (negBV a)).toNat := by
    rw [masked_comp]; exact (BitVec.toNat_xor _ _).symm
  rw [navail, nconst_eq, nmask_eq, x, anyEq_masked, anyEq_masked]
  simp only [availableB, isMaskedConst]

abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat

noncomputable def quickSpec (k : Nat) (ws : List DWire) (p : BoundPool) : QS :=
  let d := p.1.toNat
  let pm := p.2.2.2.map (nmask d)
  let ms := ws.map (fun w : DWire => nmask d w.1)
  (d, ms.countP (nconst d), p.2.1, Nat.add k p.2.2.1,
    (ms.map fun m => cond (navail d pm m) 0 1).sum, ms, pm)

noncomputable def forcePool {β : Type} (k : Nat) (ws : List DWire) (p : BoundPool) (f : QS → β) : β :=
  force p.1.toNat fun d => forceMap (nmask d) p.2.2.2 fun pm =>
  forceMap (fun w : DWire => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.2.1 fun l => force (Nat.add k p.2.2.1) fun t =>
  force (ms.map fun m => cond (navail d pm m) 0 1).sum fun v => f (d, c, l, t, v, ms, pm)

theorem forcePool_eq {β : Type} (k ws p) (f : QS → β) : forcePool k ws p f = f (quickSpec k ws p) := by
  simp only [forcePool, force_eq, forceMap_eq]; rfl

noncomputable def forcePools {β : Type} (k : Nat) (ws : List DWire) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool k ws p fun q => ih fun qs => f (q :: qs)) ps

theorem forcePools_eq {β : Type} (k ws ps) (f : List QS → β) :
    forcePools k ws ps f = f (ps.map (quickSpec k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool k ws p (fun q => forcePools k ws ps fun qs => f (q :: qs)) = _
    rw [forcePool_eq, ih]; rfl

noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.1 s.2.2.2.2.2.2
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))

theorem delTwo_sum {α} [BEq α] [LawfulBEq α] (f : α → Nat) {ws : List α} {a b : α}
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List α} {x : α} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons, List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha; have e2 := er hb; have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo, delOne, Bool.false_eq_true, ite_true, ite_false, cond_true, cond_false] <;> omega

theorem keptCount {α} [BEq α] [LawfulBEq α] (p : α → Bool) (ws : List α) (a b : α) (ka kb : Bool) :
    ws.countP p - (if ka then 0 else (p a).toNat) - (if kb then 0 else (p b).toNat) ≤
    (delTwo ws a b ka kb).countP p := by
  have lb (l : List α) (x : α) (k : Bool) : l.countP p ≤ (delOne l x k).countP p + (if k then 0 else (p x).toNat) := by
    cases k
    · simp only [delOne, Bool.false_eq_true, ite_false, List.countP_erase]
      split
      next h => simp [h.2]; omega
      next => omega
    · simp [delOne]
  have h1 := lb ws a ka; have h2 := lb (delOne ws a ka) b kb
  simp only [delTwo]; omega

theorem fastCost_sound {raw T} {p : BoundPool} (vp : ValidPool raw T p)
    {k : Nat} {ws : List DWire} {i j op : Nat} {ka kb : Bool}
    (hi : i < ws.length) (hj : j < ws.length) (hij : i ≠ j) (hop : op < 4)
    (nd : (ws.map Prod.fst).Nodup)
    (hfresh : binBV op (ws[i]).1 (ws[j]).1 ∉ ws.map Prod.fst)
    (hfc : fastCost (quickSpec k ws p) i j op ka kb = true) :
    ImpossibleBV T k (binBV op (ws[i]).1 (ws[j]).1 :: (delTwo ws ws[i] ws[j] ka kb).map Prod.fst).toFinset := by
  have ha : ws[i] ∈ ws := List.getElem_mem hi
  have hb : ws[j] ∈ ws := List.getElem_mem hj
  have hne1 : (ws[i]).1 ≠ (ws[j]).1 := fun e => hij ((List.Nodup.getElem_inj_iff nd (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e))
  have hne : ws[i] ≠ ws[j] := fun e => hne1 (congrArg Prod.fst e)
  let a := ws[i]; let b := ws[j]; let rest := delTwo ws a b ka kb
  have hsub : rest.Sublist ws := delTwo_sub ws a b ka kb
  have ndc : (binBV op a.1 b.1 :: rest.map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => hfresh ((hsub.map _).subset hm), nd.sublist (hsub.map _)⟩
  have gget (t : Nat) (ht : t < ws.length) :
      (ws.map (fun w : DWire => nmask p.1.toNat w.1)).getD t 0 = nmask p.1.toNat (ws[t]).1 := by
    simp [List.getD_eq_getElem?_getD, ht]
  have su : ((ws.map (fun w : DWire => nmask p.1.toNat w.1)).map
      fun m => cond (navail p.1.toNat (p.2.2.2.map (nmask p.1.toNat)) m) 0 1).sum =
      (ws.map fun w => cond (availableB p.1 p.2.2.2 w.1) 0 1).sum := by
    rw [List.map_map]; refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
    change cond (navail p.1.toNat (p.2.2.2.map (nmask p.1.toNat)) (nmask p.1.toNat w.1)) 0 1 = _
    rw [navail_eq]
  have nloss_e (w : DWire) (kp : Bool) :
      nloss p.1.toNat (nmask p.1.toNat w.1) kp = if kp then 0 else (isMaskedConst p.1 w.1).toNat := by
    rw [nloss, nconst_eq]
    cases kp
    · cases isMaskedConst p.1 w.1 <;> rfl
    · rfl
  simp only [fastCost, quickSpec, force_eq, gget i hi, gget j hj, su, List.countP_map, Function.comp_def,
    nconst_eq, nloss_e] at hfc
  change and (Nat.beq (ws.map fun w => cond (availableB p.1 p.2.2.2 w.1) 0 1).sum
    (Nat.add (cond ka 0 (cond (navail p.1.toNat (p.2.2.2.map (nmask p.1.toNat)) (nmask p.1.toNat a.1)) 0 1))
      (cond kb 0 (cond (navail p.1.toNat (p.2.2.2.map (nmask p.1.toNat)) (nmask p.1.toNat b.1)) 0 1)))) _ = true at hfc
  have zeq : zN op (nmask p.1.toNat a.1) (nmask p.1.toNat b.1) = nmask p.1.toNat (binBV op a.1 b.1) := zN_mask op p.1 a.1 b.1
  rw [zeq, nconst_eq, navail_eq, navail_eq, navail_eq] at hfc
  simp only [Nat.add_eq, Nat.sub_eq, Nat.succ_eq_add_one, Bool.and_eq_true, Nat.beq_eq] at hfc
  obtain ⟨hu, hcond⟩ := hfc
  have hsum := delTwo_sum (fun w : DWire => cond (availableB p.1 p.2.2.2 w.1) 0 1) ha hb hne ka kb
  change (rest.map fun w => cond (availableB p.1 p.2.2.2 w.1) 0 1).sum =
      (ws.map fun w => cond (availableB p.1 p.2.2.2 w.1) 0 1).sum -
      cond ka 0 (cond (availableB p.1 p.2.2.2 a.1) 0 1) -
      cond kb 0 (cond (availableB p.1 p.2.2.2 b.1) 0 1) at hsum
  rw [hu] at hsum
  have hzero : (rest.map fun w : DWire => cond (availableB p.1 p.2.2.2 w.1) 0 1).sum = 0 := by omega
  have hknown : ∀ v ∈ rest.map Prod.fst, availableB p.1 p.2.2.2 v = true := by
    intro _ hm; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    have hv := List.sum_eq_zero_iff.mp hzero _ (List.mem_map_of_mem hw)
    cases e : availableB p.1 p.2.2.2 w.1
    · simp [e] at hv
    · rfl
  have hkc := keptCount (fun w : DWire => isMaskedConst p.1 w.1) ws a b ka kb
  have hcm : (binBV op a.1 b.1 :: rest.map Prod.fst).countP (isMaskedConst p.1) =
      rest.countP (fun w : DWire => isMaskedConst p.1 w.1) + (isMaskedConst p.1 (binBV op a.1 b.1)).toNat := by
    simp only [List.countP_cons, List.countP_map, Function.comp_def]
    cases isMaskedConst p.1 (binBV op a.1 b.1) <;> simp
  have ca : isMaskedConst p.1 (binBV op a.1 b.1) = true → availableB p.1 p.2.2.2 (binBV op a.1 b.1) = true := by
    intro h; simp only [availableB, isMaskedConst, Bool.or_eq_true] at h ⊢; exact Or.inl (Or.inl h)
  let ch : Choice := (op, a.1, b.1)
  have hcv : choiceVal ch = binBV op a.1 b.1 := rfl
  generalize hC : (ws.countP (fun w => isMaskedConst p.1 w.1) - (if ka then 0 else (isMaskedConst p.1 a.1).toNat) -
      (if kb then 0 else (isMaskedConst p.1 b.1).toNat)) = C at hcond hkc
  change C ≤ rest.countP (fun w => isMaskedConst p.1 w.1) at hkc
  cases h1 : Nat.ble (k + p.2.2.1 + 1) (p.2.1 + C)
  · rw [h1] at hcond
    cases h2 : Nat.ble (k + p.2.2.1) (p.2.1 + C)
    · rw [h2] at hcond; simp at hcond
    · rw [h2] at hcond
      have hl2 := Nat.ble_eq.mp h2
      simp only [Bool.cond_true, Bool.cond_false] at hcond
      have haz := ca hcond
      exact valid_exclude vp k (rest.map Prod.fst) ch false hknown haz (by rw [hcv, hcm, hcond]; simp; omega) ndc
  · rw [h1] at hcond
    have hl1 := Nat.ble_eq.mp h1
    simp only [Bool.cond_true, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hcond
    rcases hcond with haz | ⟨hl2, haa, hbb⟩
    · exact valid_exclude vp k (rest.map Prod.fst) ch false hknown haz (by rw [hcv, hcm]; simp; omega) ndc
    · have hcok : choiceOK p.1 p.2.2.2 ch = true := by simp [choiceOK, ch, hop, haa, hbb]
      exact valid_exclude vp k (rest.map Prod.fst) ch true hknown hcok (by rw [hcv, hcm]; simp; omega) ndc

structure Forest where
  vmask : Nat
  target : Sig
  cap : Nat
  pos : List Row
  neg : List Row
  rawCols : List (Nat × Nat)
  autos : List (List Nat)
  cuts : List CutSpec
  levels : Nat → Option (BTree NodeData)
  maps : Nat → BST

def Forest.rawD (g : Forest) : List DWire :=
  (rawOf g.vmask).zipWith (fun s c => (s, c.1, c.2)) g.rawCols

def Forest.nodeWires (g : Forest) (nd : NodeData) : List DWire :=
  let depth := nd.1 &&& 15
  let liveMask := (nd.1 >>> 4) &&& 65535
  let ops := (nd.1 >>> 20) + (nd.2.1 <<< 40)
  selectLive liveMask (decodeDBank depth ops g.rawD)

def Forest.nodeVals (g : Forest) (nd : NodeData) : List Sig :=
  (g.nodeWires nd).map Prod.fst

def rawPermN (vmask : Nat) (perm : List Nat) : List Nat :=
  ([0, 1, 2, 3, 4, 5] : List Nat).filterMap fun i =>
    if vmask.testBit i then some (allVars6.getD (perm.getD i 0) 0).toNat else none

noncomputable def fastPermState (g : Forest) (k : Nat) (tag : Nat) : Option (List Nat) :=
  ((g.maps k).find tag).bind fun (path, ai) =>
  (g.levels (k - 1)).bind fun tree =>
  (g.autos[ai]?).map fun perm =>
    let x := tree.get path
    selectLive ((x.1 >>> 4) &&& 65535) (decodeN (x.1 &&& 15) ((x.1 >>> 20) + (x.2.1 <<< 40)) (rawPermN g.vmask perm))

def rowPermSurjB (p : List Nat) : Bool :=
  (List.range 64).all fun y =>
    (List.range 64).any fun x =>
      (rowPerm p ⟨x % 64, Nat.mod_lt _ (by decide)⟩).val == y

theorem rowPermSurjB_sound {p : List Nat} (h : rowPermSurjB p = true) :
    Function.Surjective (rowPerm p) := by
  intro y
  have hy := List.all_eq_true.mp h y.val (List.mem_range.mpr y.isLt)
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hy
  exact ⟨⟨x % 64, Nat.mod_lt _ (by decide)⟩, Fin.ext (beq_iff_eq.mp hx)⟩

def autoCheck (T : Sig) (p : List Nat) : Bool :=
  rowPermSurjB p && (sigPerm p T == T) &&
  ([0, 1, 2, 3, 4, 5] : List Nat).all (fun i => sigPerm p (allVars6.getD i 0) == allVars6.getD (p.getD i 0) 0)

theorem autoCheck_rotate {T : Sig} {p : List Nat} (hok : autoCheck T p = true)
    {k : Nat} {ws : List Sig} (himp : ImpossibleBV T k ws.toFinset) :
    ImpossibleBV T k (ws.map (sigPerm p)).toFinset := by
  simp only [autoCheck, Bool.and_eq_true, beq_iff_eq] at hok
  have hsurj := rowPermSurjB_sound hok.1.1
  have hbij : Function.Bijective (rowPerm p) := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  obtain ⟨invF, hinvL, hinvR⟩ := Function.bijective_iff_has_inverse.mp hbij
  have hinvSurj : Function.Surjective invF := fun r => ⟨rowPerm p r, hinvL r⟩
  have hinvSig (a : Sig) : rename6 invF (sigPerm p a) = a := by
    apply bitBV_ext; intro r; rw [bit6_rename, sigPerm, bit6_rename, hinvR]
  have hTinv : rename6 invF T = T := by conv => lhs; rw [← hok.1.2]; exact hinvSig T
  intro t ht hlive
  have hrun := live6_rename hlive invF hinvSurj
  rw [hTinv] at hrun
  have hback : (ws.map (sigPerm p)).toFinset.image (rename6 invF) = ws.toFinset := by
    ext a; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa only [hinvSig] using hw
    · intro ha; exact ⟨_, ⟨a, ha, rfl⟩, hinvSig a⟩
  rw [hback] at hrun
  exact himp t ht hrun

theorem zipWith_fst_map {α β γ : Type} (f : α → β → γ) (g : γ → α) (h : ∀ a b, g (f a b) = a)
    (xs : List α) (ys : List β) (hlen : xs.length = ys.length) :
    (xs.zipWith f ys).map g = xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys => simp [h, ih ys (by simpa using hlen)]

theorem filterMap_map_eq {α β γ : Type} (l : List α) (p : α → Bool) (f : α → β) (g : β → γ) :
    (l.filterMap fun x => if p x then some (f x) else none).map g =
    l.filterMap fun x => if p x then some (g (f x)) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons]
    cases p a <;> simp [ih]

theorem fastPermState_sound (g : Forest) (k tag : Nat) {ys : List Nat}
    (hlen : (rawOf g.vmask).length = g.rawCols.length)
    (hauto : ∀ p ∈ g.autos, autoCheck g.target p = true)
    (hprev : ∀ tree, g.levels (k - 1) = some tree → ∀ p, ImpossibleBV g.target (k - 1) (g.nodeVals (tree.get p)).toFinset)
    (h : fastPermState g k tag = some ys) :
    ∃ xs : List Sig, ys = xs.map BitVec.toNat ∧ ImpossibleBV g.target (k - 1) xs.toFinset := by
  unfold fastPermState at h
  cases hf : (g.maps k).find tag with
  | none => simp [hf] at h
  | some pr =>
    obtain ⟨path, ai⟩ := pr
    simp only [hf, Option.bind_some] at h
    cases hl : g.levels (k - 1) with
    | none => simp [hl] at h
    | some tree =>
      simp only [hl, Option.bind_some] at h
      cases ha : g.autos[ai]? with
      | none => simp [ha] at h
      | some perm =>
        simp only [ha, Option.map_some, Option.some.injEq] at h
        have hok := hauto perm (List.mem_of_getElem? ha)
        have hok' := hok
        simp only [autoCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok'
        rcases hnd : tree.get path with ⟨p0, p1, hpacked⟩
        rw [hnd] at h
        refine ⟨(g.nodeVals (p0, p1, hpacked)).map (sigPerm perm), ?_, ?_⟩
        · let F (a : Sig) : Nat := (sigPerm perm a).toNat
          have F0 : F zeroBV = 0 := by
            change (rename6 (rowPerm perm) zeroBV).toNat = 0
            rw [(rename6_const _).1]; simp [zeroBV]
          have Fb (op a b) : F (binBV op a b) = zN op (F a) (F b) := by
            change (sigPerm perm (binBV op a b)).toNat = zN op (sigPerm perm a).toNat (sigPerm perm b).toNat
            rw [zN_full, sigPerm, rename6_bin]; rfl
          have hrawF : g.rawD.map (fun w => F w.1) = rawPermN g.vmask perm := by
            have h1 : g.rawD.map Prod.fst = rawOf g.vmask :=
              zipWith_fst_map _ Prod.fst (fun _ _ => rfl) _ _ hlen
            rw [show g.rawD.map (fun w => F w.1) = (g.rawD.map Prod.fst).map F by rw [List.map_map]; rfl, h1]
            unfold rawOf rawPermN
            rw [filterMap_map_eq]
            apply List.filterMap_congr; intro i hi
            split; · congr 1; exact congrArg BitVec.toNat (hok'.2 i hi)
            · rfl
          rw [← h]; unfold Forest.nodeVals Forest.nodeWires
          rw [List.map_map, List.map_map, selectLive_map]
          change selectLive ((p0 >>> 4) &&& 65535) (decodeN (p0 &&& 15) ((p0 >>> 20) + (p1 <<< 40)) (rawPermN g.vmask perm)) =
            selectLive ((p0 >>> 4) &&& 65535) ((decodeDBank (p0 &&& 15) ((p0 >>> 20) + (p1 <<< 40)) g.rawD).map fun w => F w.1)
          rw [decodeN_eq F F0 Fb, hrawF]
        · exact autoCheck_rotate hok (hnd ▸ hprev tree hl path)

def buildRule (g : Forest) (ops depth : Nat) (bank : List DWire) (ci paid : Nat) : Option BoundPool :=
  (g.cuts[ci]?).bind fun c =>
    let cs := chosenSteps bank ops paid depth
    (makePool c.dom (rawOf g.vmask) cs).map fun pool => (c.dom, c.L, cs.length, pool)

theorem buildRule_sound (g : Forest)
    (hcuts : ∀ c ∈ g.cuts, Slice (rawOf g.vmask) g.target c.dom c.L)
    {ops depth bank ci paid p} (h : buildRule g ops depth bank ci paid = some p) :
    ValidPool (rawOf g.vmask) g.target p := by
  unfold buildRule at h
  cases hc : g.cuts[ci]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.bind_some] at h
    cases hm : makePool c.dom (rawOf g.vmask) (chosenSteps bank ops paid depth) with
    | none => simp [hm] at h
    | some pool =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      subst p
      exact build_valid (hcuts c (List.mem_of_getElem? hc)) _ hm

noncomputable def linkAt (fl : Nat → Option (List Nat)) (wsN : List Nat) (totH : Nat)
    (x y zVal : Nat) (ka kb : Bool) : Bool :=
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq zVal ys)
      (and (wsN.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
        (ys.all fun v => or (Nat.beq v zVal) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v wsN)))))
    (fl (Nat.add (kwN zVal) (Nat.sub (Nat.sub totH (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))

theorem unique_fst {ws : List DWire} (nd : (ws.map Prod.fst).Nodup) {a b : DWire}
    (ha : a ∈ ws) (hb : b ∈ ws) (eq : a.1 = b.1) : a = b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haT <;> rcases List.mem_cons.mp hb with rfl | hbT
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbT))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haT))
    · exact ih ht haT hbT

theorem mem_delOne {α} [BEq α] [LawfulBEq α] {v : List α} (nd : v.Nodup) (a w : α) (k : Bool) :
    w ∈ delOne v a k ↔ w ∈ v ∧ (w ≠ a ∨ k = true) := by
  cases k <;> simp [delOne, nd.mem_erase_iff, and_comm]

theorem kept_value {ws : List DWire} (nd : (ws.map Prod.fst).Nodup) {a b : DWire}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v ≠ a.1 ∨ ka = true) ∧ (v ≠ b.1 ∨ kb = true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo, List.mem_map, mem_delOne wn, mem_delOne dn]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨_, hw.1.1, rfl⟩, hw.1.2.imp (fun ne eq => ne (unique_fst nd hw.1.1 ha eq)) id,
      hw.2.imp (fun ne eq => ne (unique_fst nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w, hm, rfl⟩, h1, h2⟩
    exact ⟨w, ⟨⟨hm, h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
      h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩, rfl⟩

theorem linkAt_sound {T : Sig} {k : Nat} {fl : Nat → Option (List Nat)}
    {ws : List DWire} {i j op : Nat} {ka kb : Bool}
    (nd : (ws.map Prod.fst).Nodup) (hi : i < ws.length) (hj : j < ws.length) (hij : i ≠ j)
    (hfl : ∀ tag ys, fl tag = some ys → ∃ xs : List Sig, ys = xs.map BitVec.toNat ∧ ImpossibleBV T k xs.toFinset)
    (h : linkAt fl (ws.map fun w => w.1.toNat) ((ws.map fun w => kwN w.1.toNat).sum)
          (ws[i]).1.toNat (ws[j]).1.toNat (binBV op (ws[i]).1 (ws[j]).1).toNat ka kb = true) :
    ImpossibleBV T k (binBV op (ws[i]).1 (ws[j]).1 :: (delTwo ws ws[i] ws[j] ka kb).map Prod.fst).toFinset := by
  let a := ws[i]; let b := ws[j]; let z := binBV op a.1 b.1
  have ha : a ∈ ws := List.getElem_mem hi
  have hb : b ∈ ws := List.getElem_mem hj
  have hne1 : a.1 ≠ b.1 := fun e => hij ((List.Nodup.getElem_inj_iff nd (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e))
  have hne : a ≠ b := fun e => hne1 (congrArg Prod.fst e)
  unfold linkAt at h
  generalize Nat.add (kwN z.toNat) _ = tag at h
  cases hf : fl tag with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs, rfl, himp⟩ := hfl tag ys hf
    rw [hf] at h
    simp only [forceMap_eq, List.map_id', Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      anyEq_iff, Nat.beq_eq, Bool.not_eq_true'] at h
    obtain ⟨h1, h2, h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w, hw, e⟩ := List.mem_map.mp hv; exact BitVec.toNat_inj.mp e ▸ hw
    have hset : (z :: (delTwo ws a b ka kb).map Prod.fst).toFinset = xs.toFinset := by
      ext v; simp only [List.mem_toFinset, List.mem_cons]
      constructor
      · rintro (rfl | hv)
        · exact back h1
        · obtain ⟨hw, va, vb⟩ := (kept_value nd ha hb ka kb v).mp hv
          obtain ⟨w, hm, rfl⟩ := List.mem_map.mp hw
          rcases h2 _ (List.mem_map_of_mem hm) with ⟨hka, e⟩ | ⟨hkb, e⟩ | hm2
          · rcases va with va | va
            · exact absurd (BitVec.toNat_inj.mp e) va
            · simp [va] at hka
          · rcases vb with vb | vb
            · exact absurd (BitVec.toNat_inj.mp e) vb
            · simp [vb] at hkb
          · exact back hm2
      · intro hv
        rcases h3 _ (List.mem_map_of_mem hv) with e | ⟨⟨hva, hvb⟩, hm⟩
        · exact Or.inl (BitVec.toNat_inj.mp e)
        · refine Or.inr ((kept_value nd ha hb ka kb v).mpr ⟨?_, ?_, ?_⟩)
          · obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
            exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
          · rcases hva with rfl | hne'
            · exact Or.inr rfl
            · exact Or.inl fun e => by subst e; rw [Nat.beq_refl] at hne'; exact Bool.noConfusion hne'
          · rcases hvb with rfl | hne'
            · exact Or.inr rfl
            · exact Or.inl fun e => by subst e; rw [Nat.beq_refl] at hne'; exact Bool.noConfusion hne'
    rwa [hset]

noncomputable def checkMove (fl : Nat → Option (List Nat)) (qs : List QS)
    (k n allW totH : Nat) (cov : CovN) (wsN wsC : List Nat)
    (i j op xi yi ci cj cz : Nat) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if Nat.ble (Nat.succ k) len then true else
  force (restCovN cov ci cj ka kb) fun rs =>
  if !(Nat.beq (Nat.lor rs cz) allW) then true else
  force (zN op xi yi) fun zVal =>
  if or (Nat.beq zVal 0) (or (Nat.beq zVal 18446744073709551615) (anyEq zVal wsN)) then true else
  or (qs.any fun s => fastCost s i j op ka kb)
     (linkAt fl wsN totH xi yi zVal ka kb)

noncomputable def checkPairOp (fl : Nat → Option (List Nat)) (qs : List QS)
    (k n allW totH : Nat) (cov : CovN) (wsN wsP wsQ wsC : List Nat) (i j op : Nat) : Bool :=
  force (wsP.getD i 0) fun pi => force (wsP.getD j 0) fun pj =>
  force (wsQ.getD i 0) fun qi => force (wsQ.getD j 0) fun qj =>
  force (Nat.xor (zN op pi pj) (zN op qi qj)) fun cz =>
  let xi := wsN.getD i 0; let yi := wsN.getD j 0
  let ci := wsC.getD i 0; let cj := wsC.getD j 0
  let f := checkMove fl qs k n allW totH cov wsN wsC i j op xi yi ci cj cz
  and (and (f false false) (f true false)) (and (f false true) (f true true))

noncomputable def checkPair (fl : Nat → Option (List Nat)) (qs : List QS)
    (k n allW totH : Nat) (cov : CovN) (wsN wsP wsQ wsC : List Nat) (i j : Nat) : Bool :=
  let f := checkPairOp fl qs k n allW totH cov wsN wsP wsQ wsC i j
  and (and (f 0) (f 1)) (and (f 2) (f 3))

noncomputable def checkPairsFrom (fl : Nat → Option (List Nat)) (qs : List QS)
    (k n allW totH : Nat) (cov : CovN) (wsN wsP wsQ wsC : List Nat) (i : Nat) : List Nat → Bool
  | [] => true
  | j :: js => and (checkPair fl qs k n allW totH cov wsN wsP wsQ wsC i j)
                   (checkPairsFrom fl qs k n allW totH cov wsN wsP wsQ wsC i js)

noncomputable def checkAllPairs (fl : Nat → Option (List Nat)) (qs : List QS)
    (k n allW totH : Nat) (cov : CovN) (wsN wsP wsQ wsC : List Nat) : List Nat → Bool
  | [] => true
  | i :: js => and (checkPairsFrom fl qs k n allW totH cov wsN wsP wsQ wsC i js)
                   (checkAllPairs fl qs k n allW totH cov wsN wsP wsQ wsC js)

noncomputable def fastNodeOK (g : Forest) (k : Nat) (nd : NodeData) : Bool :=
  let depth := nd.1 &&& 15
  let liveMask := (nd.1 >>> 4) &&& 65535
  let ops := (nd.1 >>> 20) + (nd.2.1 <<< 40)
  let bank := decodeDBank depth ops g.rawD
  let ws := selectLive liveMask bank
  let vals := ws.map Prod.fst
  and (decide vals.Nodup) (and (!(vals.contains g.target))
    (if Nat.beq k 0 then true else
      let hints := unpackHints nd.2.2
      let pools := hints.filterMap fun h => buildRule g ops depth bank h.1 h.2
      forceMap (fun w : DWire => w.1.toNat) ws fun wsN =>
      forceMap (fun w : DWire => w.2.1) ws fun wsP =>
      forceMap (fun w : DWire => w.2.2) ws fun wsQ =>
      forceMap dcol ws fun wsC =>
      force (wsN.map kwN).sum fun totH =>
      let cov := covOfCols wsC
      let allW := allOnesNat g.pos.length
      forcePools (k - 1) ws pools fun qs =>
      checkAllPairs (fastPermState g k) qs k ws.length allW totH cov wsN wsP wsQ wsC (List.range ws.length)))

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  binBV d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [h.mem_erase_iff]

theorem enum_step {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 4 → ∀ ka kb, a ≠ b → binBV d a b ∉ ws →
      properBV (binBV d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleBV T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleBV T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveBV.ind with
  | stop _ => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : binBV d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveBV_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U); let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;>
        by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have nd : (childTwo ws a b d ka kb).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))),
        kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (binBV d a b) U := by
      change (binBV d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := liveBV_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w = a ∧ k = true) ∨ w ∈ v := by cases k <;> simp [kept]

theorem binary_front {ws : List DWire} (nd : (ws.map Prod.fst).Nodup) {a b : DWire}
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a.1 ≠ b.1) (d : Nat) (ka kb : Bool) :
    (binBV d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f := Prod.fst) ha
  have bv' := List.mem_map_of_mem (f := Prod.fst) hb
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
    kept_value nd ha hb, keep_mem, (nd.erase _).mem_erase_iff, nd.mem_erase_iff]
  by_cases va : v = a.1 <;> by_cases vb : v = b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : d < 4) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
    keep_mem, (nd.erase _).mem_erase_iff, nd.mem_erase_iff, binBV_flip hd a b]
  tauto

theorem checkAllPairs_at {fl qs k n allW totH cov wsN wsP wsQ wsC}
    {js : List Nat} (h : checkAllPairs fl qs k n allW totH cov wsN wsP wsQ wsC js = true)
    {i j : Nat} (hi : i ∈ js) (hj : j ∈ js) (hij : i ≠ j) :
    checkPair fl qs k n allW totH cov wsN wsP wsQ wsC i j = true ∨
    checkPair fl qs k n allW totH cov wsN wsP wsQ wsC j i = true := by
  have from_at {a : Nat} {l : List Nat} (hl : checkPairsFrom fl qs k n allW totH cov wsN wsP wsQ wsC a l = true)
      {b : Nat} (hb : b ∈ l) : checkPair fl qs k n allW totH cov wsN wsP wsQ wsC a b = true := by
    induction l with
    | nil => simp at hb
    | cons x l ih =>
      simp only [checkPairsFrom, Bool.and_eq_true] at hl
      rcases List.mem_cons.mp hb with rfl | hbT
      · exact hl.1
      · exact ih hl.2 hbT
  induction js with
  | nil => simp at hi
  | cons a js ih =>
    simp only [checkAllPairs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hi with rfl | hiT
    · exact Or.inl (from_at h.1 ((List.mem_cons.mp hj).resolve_left (Ne.symm hij)))
    · rcases List.mem_cons.mp hj with rfl | hjT
      · exact Or.inr (from_at h.1 hiT)
      · exact ih h.2 hiT hjT

theorem fastNodeOK_sound (g : Forest) (k : Nat) (nd : NodeData)
    (hlen : (rawOf g.vmask).length = g.rawCols.length)
    (hcrit : CritOK g.target g.pos g.neg)
    (hrawF : ∀ w ∈ g.rawD, Faithful g.pos g.neg w)
    (hcuts : ∀ c ∈ g.cuts, Slice (rawOf g.vmask) g.target c.dom c.L)
    (hauto : ∀ p ∈ g.autos, autoCheck g.target p = true)
    (hprev : k > 0 → ∀ tree, g.levels (k - 1) = some tree →
      ∀ p, ImpossibleBV g.target (k - 1) (g.nodeVals (tree.get p)).toFinset)
    (hok : fastNodeOK g k nd = true) :
    ImpossibleBV g.target k (g.nodeVals nd).toFinset := by
  let depth := nd.1 &&& 15
  let liveMask := (nd.1 >>> 4) &&& 65535
  let ops := (nd.1 >>> 20) + (nd.2.1 <<< 40)
  let hints := unpackHints nd.2.2
  unfold fastNodeOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hok
  obtain ⟨hnd, hout, hbody⟩ := hok
  let bank := decodeDBank depth ops g.rawD
  let ws := selectLive liveMask bank
  change ImpossibleBV g.target k (ws.map Prod.fst).toFinset
  by_cases hk0 : k = 0
  · subst hk0; intro t ht hlive
    have : t = 0 := by omega
    subst this; obtain ⟨hS, _⟩ := hlive
    exact hout (List.mem_toFinset.mp (by rw [hS]; exact Finset.mem_singleton_self _))
  have hkpos : k > 0 := by omega
  have hk0b : Nat.beq k 0 = false := Bool.eq_false_iff.mpr fun h => hk0 (Nat.eq_of_beq_eq_true h)
  simp only [hk0b, Bool.false_eq_true, ite_false, forceMap_eq, force_eq, forcePools_eq] at hbody
  let pools := hints.filterMap fun h => buildRule g ops depth bank h.1 h.2
  have hpv : ∀ p ∈ pools, ValidPool (rawOf g.vmask) g.target p := by
    intro p hp; obtain ⟨h', _, heq⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g hcuts heq
  have hfl : ∀ tag ys, fastPermState g k tag = some ys →
      ∃ xs : List Sig, ys = xs.map BitVec.toNat ∧ ImpossibleBV g.target (k - 1) xs.toFinset :=
    fun tag ys hs => fastPermState_sound g k tag hlen hauto (hprev hkpos) hs
  have hwsF : ∀ w ∈ ws, Faithful g.pos g.neg w := fun w hw =>
    decodeDBank_faithful depth ops g.rawD hrawF w ((selectLive_sub liveMask bank).subset hw)

  have onePair (i j op : Nat) (ka kb : Bool)
      (hi : i < ws.length) (hj : j < ws.length) (hij : i ≠ j) (hop : op < 4)
      (hfr : binBV op (ws[i]).1 (ws[j]).1 ∉ ws.map Prod.fst)
      (hpr : properBV (binBV op (ws[i]).1 (ws[j]).1))
      (hcp : checkPair (fastPermState g k) (pools.map (quickSpec (k - 1) ws)) k ws.length
        (allOnesNat g.pos.length) ((ws.map fun w => w.1.toNat).map kwN).sum
        (covOfCols (ws.map dcol)) (ws.map fun w => w.1.toNat) (ws.map fun w => w.2.1)
        (ws.map fun w => w.2.2) (ws.map dcol) i j = true) :
      ImpossibleBV g.target (k - 1) (binBV op (ws[i]).1 (ws[j]).1 :: (delTwo ws ws[i] ws[j] ka kb).map Prod.fst).toFinset := by
    simp only [checkPair, Bool.and_eq_true] at hcp
    have hcop : checkPairOp (fastPermState g k) (pools.map (quickSpec (k - 1) ws)) k ws.length
        (allOnesNat g.pos.length) ((ws.map fun w => w.1.toNat).map kwN).sum
        (covOfCols (ws.map dcol)) (ws.map fun w => w.1.toNat) (ws.map fun w => w.2.1)
        (ws.map fun w => w.2.2) (ws.map dcol) i j op = true := by
      rcases op_four hop with rfl | rfl | rfl | rfl
      · exact hcp.1.1
      · exact hcp.1.2
      · exact hcp.2.1
      · exact hcp.2.2
    simp only [checkPairOp, force_eq, Bool.and_eq_true] at hcop
    have hcm : checkMove (fastPermState g k) (pools.map (quickSpec (k - 1) ws)) k ws.length
        (allOnesNat g.pos.length) ((ws.map fun w => w.1.toNat).map kwN).sum
        (covOfCols (ws.map dcol)) (ws.map fun w => w.1.toNat) (ws.map dcol) i j op
        ((ws.map fun w => w.1.toNat).getD i 0) ((ws.map fun w => w.1.toNat).getD j 0)
        ((ws.map dcol).getD i 0) ((ws.map dcol).getD j 0)
        (Nat.xor (zN op ((ws.map fun w => w.2.1).getD i 0) ((ws.map fun w => w.2.1).getD j 0))
                 (zN op ((ws.map fun w => w.2.2).getD i 0) ((ws.map fun w => w.2.2).getD j 0))) ka kb = true := by
      cases ka <;> cases kb
      · exact hcop.1.1
      · exact hcop.2.1
      · exact hcop.1.2
      · exact hcop.2.2
    have gN (t : Nat) (ht : t < ws.length) : (ws.map fun w : DWire => w.1.toNat).getD t 0 = (ws[t]).1.toNat := by
      simp [List.getD_eq_getElem?_getD, ht]
    have gP (t : Nat) (ht : t < ws.length) : (ws.map fun w : DWire => w.2.1).getD t 0 = (ws[t]).2.1 := by
      simp [List.getD_eq_getElem?_getD, ht]
    have gQ (t : Nat) (ht : t < ws.length) : (ws.map fun w : DWire => w.2.2).getD t 0 = (ws[t]).2.2 := by
      simp [List.getD_eq_getElem?_getD, ht]
    have gC (t : Nat) (ht : t < ws.length) : (ws.map dcol).getD t 0 = dcol ws[t] := by
      simp [List.getD_eq_getElem?_getD, ht]
    rw [gN i hi, gN j hj, gP i hi, gP j hj, gQ i hi, gQ j hj, gC i hi, gC j hj] at hcm
    unfold checkMove at hcm
    simp only [force_eq] at hcm

    intro t ht hlive
    have ha : ws[i] ∈ ws := List.getElem_mem hi
    have hb : ws[j] ∈ ws := List.getElem_mem hj
    have hne1 : (ws[i]).1 ≠ (ws[j]).1 := fun e => hij ((List.Nodup.getElem_inj_iff hnd (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e))
    have hne : ws[i] ≠ ws[j] := fun e => hne1 (congrArg Prod.fst e)
    let rest := delTwo ws ws[i] ws[j] ka kb
    let zD := dbin op ws[i] ws[j]
    have hsub : rest.Sublist ws := delTwo_sub ws ws[i] ws[j] ka kb
    have hndc : (zD.1 :: rest.map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hfr ((hsub.map _).subset hm), hnd.sublist (hsub.map _)⟩
    have hsz := liveBV_size hlive
    change (zD.1 :: rest.map Prod.fst).toFinset.card ≤ t + 1 at hsz
    rw [List.toFinset_card_of_nodup hndc] at hsz
    have hlenC : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = (zD.1 :: rest.map Prod.fst).length := by
      rw [List.length_cons, List.length_map, delTwo_len ws ws[i] ws[j] ka kb ha hb hne, Nat.add_comm 1]
    have hbleF : Nat.ble (Nat.succ k) (1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1))) = false := by
      apply Bool.eq_false_iff.mpr; intro hb; have := Nat.ble_eq.mp hb; omega
    rw [hbleF] at hcm; simp only [Bool.false_eq_true, ite_false] at hcm

    have hcovAll := live6_cover_eq hcrit
      (fun w hw => by rcases List.mem_cons.mp hw with rfl | hwr; exact faithful_dbin op (hwsF _ ha) (hwsF _ hb); exact hwsF _ (hsub.subset hwr))
      (show LiveBV g.target t ((zD :: rest).map Prod.fst).toFinset from hlive)
    simp only [List.map_cons, orList] at hcovAll
    rw [delTwo_cov ha hb hne ka kb] at hcovAll
    have hcovAll' : Nat.lor (restCovN (covOfCols (ws.map dcol)) (dcol ws[i]) (dcol ws[j]) ka kb) (dcol zD) = allOnesNat g.pos.length :=
      (Nat.lor_comm _ _).trans hcovAll
    have hcovEq : Nat.beq (Nat.lor (restCovN (covOfCols (ws.map dcol)) (dcol ws[i]) (dcol ws[j]) ka kb) (dcol zD)) (allOnesNat g.pos.length) = true :=
      Nat.beq_eq.mpr hcovAll'
    change (if !(Nat.beq (Nat.lor (restCovN (covOfCols (ws.map dcol)) (dcol ws[i]) (dcol ws[j]) ka kb) (dcol zD)) (allOnesNat g.pos.length)) then true else _) = true at hcm
    rw [hcovEq] at hcm; simp only [Bool.not_true, ite_false] at hcm

    rw [zN_full] at hcm
    have hz0 : Nat.beq (binBV op (ws[i]).1 (ws[j]).1).toNat 0 = false := by
      apply Bool.eq_false_iff.mpr; intro he
      exact hpr.1 (BitVec.toNat_inj.mp (by simpa [zeroBV] using Nat.eq_of_beq_eq_true he))
    have hz1 : Nat.beq (binBV op (ws[i]).1 (ws[j]).1).toNat 18446744073709551615 = false := by
      apply Bool.eq_false_iff.mpr; intro he
      have hall : (oneBV (N := 64)).toNat = 18446744073709551615 := by decide +kernel
      exact hpr.2 (BitVec.toNat_inj.mp (by rw [hall]; exact Nat.eq_of_beq_eq_true he))
    have hzFresh : anyEq (binBV op (ws[i]).1 (ws[j]).1).toNat (ws.map fun w => w.1.toNat) = false := by
      apply Bool.eq_false_iff.mpr; intro hm
      obtain ⟨w, hw, he⟩ := List.mem_map.mp ((anyEq_iff _ _).mp hm)
      exact hfr (BitVec.toNat_inj.mp he.symm ▸ List.mem_map_of_mem hw)
    rw [hz0, hz1, hzFresh] at hcm
    simp only [Bool.or_false, Bool.false_eq_true, ite_false, Bool.or_eq_true, List.any_eq_true] at hcm
    rcases hcm with ⟨_, hqm, hfc⟩ | hlk
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hqm
      exact fastCost_sound (hpv p hp) hi hj hij hop hnd hfr hfc t ht hlive
    · have hsum : ((ws.map fun w : DWire => w.1.toNat).map kwN).sum = (ws.map fun w : DWire => kwN w.1.toNat).sum := by
        rw [List.map_map]; rfl
      rw [hsum] at hlk
      exact linkAt_sound hnd hi hj hij hfl hlk t ht hlive

  apply enum_step hnd hout
  intro a ha b hb d hd ka kb hab hfr hpr _
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
  have hij : i ≠ j := fun e => hab (by subst e; rfl)
  rcases checkAllPairs_at hbody (List.mem_range.mpr hi) (List.mem_range.mpr hj) hij with hcp | hcp
  · rw [← binary_front hnd (List.getElem_mem hi) (List.getElem_mem hj) hab]
    exact onePair i j d ka kb hi hj hij hd hfr hpr hcp
  · rw [childTwo_swap _ hnd _ _ d hd ka kb, ← binary_front hnd (List.getElem_mem hj) (List.getElem_mem hi) (Ne.symm hab)]
    exact onePair j i (flipOp d) kb ka hj hi (Ne.symm hij) (flipOp_lt hd)
      (binBV_flip (N := 64) hd _ _ ▸ hfr) (binBV_flip (N := 64) hd _ _ ▸ hpr) hcp

def graphValid (g : Forest) (baseOf : Nat → List Sig × Sig × Nat) : Bool :=
  ((rawOf g.vmask).length == g.rawCols.length) &&
  (List.range g.pos.length).all (fun i =>
    bitBV (g.pos.getD i ⟨0, by decide⟩) g.target != bitBV (g.neg.getD i ⟨0, by decide⟩) g.target) &&
  g.rawD.all (fun w =>
    (List.range g.pos.length).all (fun i =>
      (w.2.1.testBit i == bitBV (g.pos.getD i ⟨0, by decide⟩) w.1) &&
      (w.2.2.testBit i == bitBV (g.neg.getD i ⟨0, by decide⟩) w.1)) &&
    decide (w.2.1 < 2 ^ g.pos.length) && decide (w.2.2 < 2 ^ g.pos.length)) &&
  g.cuts.all (fun c => checkCut g.vmask g.target c baseOf) &&
  g.autos.all (fun p => autoCheck g.target p)

def levelsChecked (g : Forest) : Prop :=
  ∀ k ≤ g.cap, ∀ tree, g.levels k = some tree → tree.all (fastNodeOK g k) = true

theorem forest_all (g : Forest) (baseOf : Nat → List Sig × Sig × Nat)
    (hb : ∀ k, k ≠ 0 → LowerBV (baseOf k).1 (baseOf k).2.1 (baseOf k).2.2)
    (hg : graphValid g baseOf = true) (hl : levelsChecked g) :
    ∀ k ≤ g.cap, ∀ tree, g.levels k = some tree → ∀ p, ImpossibleBV g.target k (g.nodeVals (tree.get p)).toFinset := by
  unfold graphValid at hg
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hlen, hcrit⟩, hrawF⟩, hcuts⟩, hautos⟩ := hg
  have hcrit' : CritOK g.target g.pos g.neg := fun i hi => hcrit i (List.mem_range.mpr hi)
  have hrawF' : ∀ w ∈ g.rawD, Faithful g.pos g.neg w := fun w hw => by
    have := hrawF w hw; exact ⟨fun i hi => this.1.1 i (List.mem_range.mpr hi), this.1.2, this.2⟩
  have hcuts' : ∀ c ∈ g.cuts, Slice (rawOf g.vmask) g.target c.dom c.L :=
    fun c hc => checkCut_sound hb (hcuts c hc)
  intro k
  induction k with
  | zero =>
    intro hk tree htree p
    exact fastNodeOK_sound g 0 (tree.get p) hlen hcrit' hrawF' hcuts' hautos (by omega)
      (BTree.get_all (hl 0 hk tree htree) p)
  | succ k ih =>
    intro hk tree htree p
    exact fastNodeOK_sound g (k + 1) (tree.get p) hlen hcrit' hrawF' hcuts' hautos
      (fun _ t ht q => ih (by omega) t ht q)
      (BTree.get_all (hl (k + 1) hk tree htree) p)

def rootCheck (g : Forest) : Bool :=
  properB g.target && plainWordBV g.target && (rawOf g.vmask).all plainWordBV &&
  (rawOf g.vmask).all (essentialCheck6 g.target (rawOf g.vmask)) &&
  match g.levels g.cap with
  | none => false
  | some tree =>
    let vals := g.nodeVals (tree.get 0)
    vals.all (fun v => (rawOf g.vmask).contains v) && (rawOf g.vmask).all (fun v => vals.contains v)

theorem lower_forest (g : Forest) (baseOf : Nat → List Sig × Sig × Nat)
    (hb : ∀ k, k ≠ 0 → LowerBV (baseOf k).1 (baseOf k).2.1 (baseOf k).2.2)
    (hg : graphValid g baseOf = true) (hl : levelsChecked g) (hr : rootCheck g = true) :
    LowerBV (rawOf g.vmask) g.target (g.cap + 1) := by
  unfold rootCheck at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨hp, hpt⟩, hpr⟩, hess⟩, hroot⟩ := hr
  cases hlev : g.levels g.cap with
  | none => simp [hlev] at hroot
  | some tree =>
    simp only [hlev, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hroot
    have himp := forest_all g baseOf hb hg hl g.cap (Nat.le_refl _) tree hlev 0
    have heq : (g.nodeVals (tree.get 0)).toFinset = (rawOf g.vmask).toFinset := by
      ext v; simp only [List.mem_toFinset]; exact ⟨hroot.1 v, hroot.2 v⟩
    rw [heq] at himp
    exact lowerBV_impossible (proper_of hp) hpt hpr
      (fun a ha => essentialCheck6_sound (List.all_eq_true.mp hess a ha)) himp

noncomputable section CertData
def tM3 : Sig := 0xe8e8e8e8e8e8e8e8#64
def M3P : List Row := mkRows [3,5,3,6,5,6]
def M3N : List Row := mkRows [1,1,2,2,4,4]
def M3R : List (Nat × Nat) := [(23,3),(45,12),(58,48)]
def M3A : List (List Nat) := [[0,1,2,3,4,5],[0,2,1,3,4,5],[1,0,2,3,4,5],[1,2,0,3,4,5],[2,0,1,3,4,5],[2,1,0,3,4,5]]
def M3C : List CutSpec := []
def M3T3 : BTree NodeData := lf 0x70 []
def M3L : Nat → Option (BTree NodeData) | 3 => some M3T3 | _ => none
def M3M : Nat → BST | _ => BE
def tM4 : Sig := 0xe880e880e880e880#64
def M4P : List Row := mkRows [7,11,7,13,7,14,11,13,11,14,13,14]
def M4N : List Row := mkRows [3,3,5,5,6,6,9,9,10,10,12,12]
def M4R : List (Nat × Nat) := [(1503,207),(2935,819),(3773,3132),(4074,4032)]
def M4A : List (List Nat) := [[0,1,2,3,4,5],[0,1,3,2,4,5],[0,2,1,3,4,5],[0,2,3,1,4,5],[0,3,1,2,4,5],[0,3,2,1,4,5],[1,0,2,3,4,5],[1,0,3,2,4,5],[1,2,0,3,4,5],[1,2,3,0,4,5],[1,3,0,2,4,5],[1,3,2,0,4,5],[2,0,1,3,4,5],[2,0,3,1,4,5],[2,1,0,3,4,5],[2,1,3,0,4,5],[2,3,0,1,4,5],[2,3,1,0,4,5],[3,0,1,2,4,5],[3,0,2,1,4,5],[3,1,0,2,4,5],[3,1,2,0,4,5],[3,2,0,1,4,5],[3,2,1,0,4,5]]
def M4C : List CutSpec := [⟨0,1,4,1,0,[3,0,1,2,4,5],0xaaaaaaaaaaaaaaaa#64⟩,⟨0,2,4,1,0,[0,3,1,2,4,5],0xcccccccccccccccc#64⟩,⟨0,4,4,1,0,[0,1,3,2,4,5],0xf0f0f0f0f0f0f0f0#64⟩,⟨0,8,4,1,0,[0,1,2,3,4,5],0xff00ff00ff00ff00#64⟩]
def M4T3 : BTree NodeData := nd (lf 0x210801000783 [0x20001]) (lf 0x2531081000473 [])
def M4T4 : BTree NodeData := nd (nd (lf 0x8010003e2 [0x30002]) (lf 0x90810002f2 [])) (lf 0x10810002f2 [0x4])
def M4M4 : BST := (BN 268178193 0 (BL 197086774 128) BE)
def M4T5 : BTree NodeData := lf 0x10001f1 [0x300020001,0x4]
def M4M5 : BST := (BN 294398772 6 (BN 245994181 129 (BN 218854910 257 (BL 205996701 7) BE) (BL 285649811 128)) (BN 338745490 0 (BL 299667920 256) (BL 411344214 1)))
def M4T6 : BTree NodeData := lf 0xf0 [0x300020001,0x4]
def M4M6 : BST := (BN 264724887 8 (BN 212638182 16 (BL 176322816 10) (BL 214470771 2)) (BN 306802326 0 (BL 287069495 4) BE))
def M4L : Nat → Option (BTree NodeData) | 3 => some M4T3 | 4 => some M4T4 | 5 => some M4T5 | 6 => some M4T6 | _ => none
def M4M : Nat → BST | 4 => M4M4 | 5 => M4M5 | 6 => M4M6 | _ => BE
def tF1 : Sig := 0xeac0a880eac0a880#64
def F1P : List Row := mkRows [7,11,7,13,7,22,11,13,25,11,13,15,30,25,22,23,27,22,23,29,25,27,30,29,30]
def F1N : List Row := mkRows [3,3,5,5,6,6,9,9,9,10,12,14,14,17,18,19,19,20,21,21,24,26,26,28,28]
def F1R : List (Nat × Nat) := [(12431327,893391),(23583351,6412851),(30334141,26090556),(33112010,32513984),(33550624,33546240)]
def F1A : List (List Nat) := [[0,1,2,3,4,5],[0,2,1,3,4,5]]
def F1C : List CutSpec := [⟨16,1,4,1,0,[3,0,1,2,4,5],0xaaaa0000aaaa#64⟩]
def F1T3 : BTree NodeData := nd (nd (lf 0x3654842100993 []) (lf 0x3654c43100953 [])) (lf 0x6054c2100963 [])
def F1T4 : BTree NodeData := nd (nd (nd (nd (lf 0x4842100792 []) (lf 0xd4931005b2 [])) (lf 0x55221004f2 [])) (nd (nd (lf 0x94c2100572 []) (lf 0xcc63100752 [])) (lf 0x14131005e2 []))) (nd (nd (nd (lf 0x54c2100572 []) (lf 0xd5131004f2 [])) (lf 0x4c43100752 [])) (nd (lf 0xc862100792 []) (lf 0x14931005b2 [])))
def F1M4 : BST := (BN 214686185 0 (BL 213824537 256) (BL 312973774 128))
def F1T5 : BTree NodeData := nd (nd (nd (lf 0x21003f1 []) (lf 0x131003f1 [0x1])) (nd (lf 0x221003f1 [0x1]) (lf 0x331003f1 []))) (nd (nd (lf 0x121003f1 []) (lf 0x231003f1 [])) (lf 0x31003f1 []))
def F1M5 : BST := (BN 279016746 896 (BN 218257977 512 (BN 201012554 1024 (BL 179934457 384) BE) (BN 239609255 1280 (BL 225157413 640) BE)) (BN 285693859 0 (BN 283810505 1152 (BL 279414984 128) BE) (BN 315353830 768 (BL 311003658 256) BE)))
def F1T6 : BTree NodeData := lf 0x1f0 [0x1]
def F1M6 : BST := (BN 320668939 640 (BN 277361623 768 (BN 253179684 384 (BL 252151608 641) (BL 258556462 256)) (BN 318082065 513 (BL 289495050 385) BE)) (BN 333527047 257 (BN 330399036 512 (BL 325056725 769) BE) (BN 356261156 128 (BL 341581755 0) BE)))
def F1L : Nat → Option (BTree NodeData) | 3 => some F1T3 | 4 => some F1T4 | 5 => some F1T5 | 6 => some F1T6 | _ => none
def F1M : Nat → BST | 4 => F1M4 | 5 => F1M5 | 6 => F1M6 | _ => BE
def tF2 : Sig := 0xeee0eca0eee0eca0#64
def F2P : List Row := mkRows [5,10,7,11,5,7,14,22,10,11,13,25,13,14,21,25,22,26,23,27,21,22,25,26,29,30]
def F2N : List Row := mkRows [1,2,3,3,4,6,6,6,8,9,9,9,12,12,17,17,18,18,19,19,20,20,24,24,28,28]
def F2R : List (Nat × Nat) := [(22863421,839181),(45032430,983278),(53834997,53489904),(63618890,62930688),(67094656,67092480)]
def F2A : List (List Nat) := [[0,1,2,3,4,5],[1,0,3,2,4,5],[2,3,0,1,4,5],[3,2,1,0,4,5]]
def F2C : List CutSpec := []
def F2T2 : BTree NodeData := lf 0x189515004001884 []
def F2T3 : BTree NodeData := nd (nd (nd (lf 0x1544401000cc3 []) (lf 0x3654c03000963 [])) (nd (lf 0x644802000aa3 []) (lf 0x625004000aa3 []))) (nd (nd (lf 0x36544010009c3 []) (lf 0x1515004000cc3 [])) (nd (lf 0x36548020009a3 []) (lf 0x36550040008e3 [])))
def F2M3 : BST := (BL 217385926 0)
def F2T4 : BTree NodeData := nd (nd (nd (nd (nd (lf 0x44010007c2 []) (lf 0x4c03000762 [])) (nd (lf 0x48020007a2 []) (lf 0x94440005d2 []))) (nd (nd (lf 0xd4910005b2 []) (lf 0x55230004f2 [])) (lf 0x95020004f2 []))) (nd (nd (nd (lf 0x95010004f2 []) (lf 0x54630005d2 [])) (nd (lf 0x94420005d2 []) (lf 0xd4940005b2 []))) (nd (nd (lf 0xd5110004f2 []) (lf 0x50040006e2 [])) (lf 0xd5120004f2 [])))) (nd (nd (nd (nd (lf 0x55010004f2 []) (lf 0xcc23000762 [])) (nd (lf 0x54420005d2 []) (lf 0x14940005b2 []))) (nd (nd (lf 0x15110004f2 []) (lf 0x95230004f2 [])) (lf 0x15120004f2 []))) (nd (nd (nd (lf 0x14910005b2 []) (lf 0x94630005d2 [])) (nd (lf 0x55020004f2 []) (lf 0xd0240006e2 []))) (nd (nd (lf 0xc4210007c2 []) (lf 0x54440005d2 [])) (lf 0xc8220007a2 []))))
def F2M4 : BST := (BN 212670877 128 (BN 184776491 384 (BN 160454222 640 (BL 120411188 0) BE) (BL 197121236 256)) (BN 238931324 768 (BL 217408818 896) (BL 325578805 512)))
def F2T5 : BTree NodeData := nd (nd (nd (nd (lf 0x10003f1 []) (lf 0x230003f1 [])) (nd (lf 0x120003f1 []) (lf 0x340003f1 []))) (nd (nd (lf 0x210003f1 []) (lf 0x140003f1 [])) (lf 0x30003f1 []))) (nd (nd (nd (lf 0x110003f1 []) (lf 0x40003f1 [])) (lf 0x220003f1 [])) (nd (nd (lf 0x20003f1 []) (lf 0x240003f1 [])) (lf 0x130003f1 [])))
def F2M5 : BST := (BN 266840303 1152 (BN 223341815 1664 (BN 205050176 2560 (BN 193721802 1280 (BN 193650435 1536 (BL 181999620 2816) BE) (BL 200837088 2688)) (BN 214425181 256 (BL 206671378 640) (BL 218030212 128))) (BN 244022866 3072 (BN 236693845 2944 (BL 235845608 1408) (BL 243901486 2432)) (BN 254610392 385 (BL 247290079 1792) (BL 265431985 2304)))) (BN 316933424 3200 (BN 286040170 0 (BN 280665185 768 (BL 277071817 512) (BL 284988959 1154)) (BN 308939669 3328 (BL 286351329 3456) (BL 311790527 896))) (BN 347912607 513 (BN 329034573 1024 (BL 320887595 384) (BL 340675345 1282)) (BN 406130143 2176 (BL 375119427 1920) (BL 438826171 2048)))))
def F2T6 : BTree NodeData := lf 0x1f0 []
def F2M6 : BST := (BN 330399036 513 (BN 291327639 384 (BN 258556462 1025 (BN 255754696 1408 (BN 253179684 385 (BL 252151608 258) BE) (BN 258290634 1155 (BL 258239243 1152) BE)) (BN 277361623 643 (BN 264808629 128 (BL 260001720 1280) BE) (BL 289495050 2))) (BN 318082065 130 (BN 310757002 1410 (BN 307502919 1024 (BL 293289554 1154) BE) (BL 315206742 1537)) (BN 324906712 256 (BN 320668939 641 (BL 318680735 1409) BE) (BL 325056725 259)))) (BN 349311468 257 (BN 335249328 1281 (BN 333527047 1026 (BN 332476804 1282 (BL 331249461 640) BE) (BL 334477325 1153)) (BN 341581755 769 (BN 339174669 1283 (BL 338720281 896) BE) (BL 348352118 1411))) (BN 363926363 768 (BN 361418184 642 (BN 356261156 897 (BL 355255152 512) BE) (BL 362447697 1027)) (BN 383377834 1538 (BN 367429849 1539 (BL 366837976 1536) BE) (BL 383659194 0)))))
def F2L : Nat → Option (BTree NodeData) | 2 => some F2T2 | 3 => some F2T3 | 4 => some F2T4 | 5 => some F2T5 | 6 => some F2T6 | _ => none
def F2M : Nat → BST | 3 => F2M3 | 4 => F2M4 | 5 => F2M5 | 6 => F2M6 | _ => BE
def tF3 : Sig := 0xeeeceaa8eeeceaa8#64
def F3P : List Row := mkRows [3,5,9,3,18,5,7,14,22,9,11,14,26,13,14,18,19,21,25,21,22,25,26,29,30]
def F3N : List Row := mkRows [1,1,1,2,2,4,6,6,6,8,10,10,10,12,12,16,17,17,17,20,20,24,24,28,28]
def F3R : List (Nat × Nat) := [(11478639,458759),(22142425,7640),(26896866,26763744),(31751812,31489536),(33526032,33521664)]
def F3A : List (List Nat) := [[0,1,2,3,4,5],[0,1,3,2,4,5]]
def F3C : List CutSpec := []
def F3T3 : BTree NodeData := nd (nd (nd (nd (lf 0x36544010009c3 []) (lf 0x2525404100ca3 [])) (nd (lf 0x36550040008e3 []) (lf 0x3654c83200933 []))) (nd (nd (lf 0x6550110008e3 []) (lf 0x36550441008d3 [])) (nd (lf 0x3654842100993 []) (lf 0x36550842008b3 [])))) (nd (nd (nd (lf 0x615011000ac3 []) (lf 0x1535484100c33 [])) (nd (lf 0x15354b4000c33 []) (lf 0x1535084200c33 []))) (nd (nd (lf 0x36548020009a3 []) (lf 0x1544c83200c33 [])) (lf 0x1525404100ca3 [])))
def F3T4 : BTree NodeData := nd (nd (nd (nd (nd (nd (nd (lf 0x44010007c2 []) (lf 0xd0641006d2 [])) (lf 0xd0240006e2 [])) (nd (lf 0x48020007a2 []) (lf 0x95321004f2 []))) (nd (nd (nd (lf 0x15110004f2 []) (lf 0xd0a42006b2 [])) (lf 0x15121004f2 [])) (nd (lf 0xd4d2000572 []) (lf 0x94841006b2 [])))) (nd (nd (nd (nd (lf 0x95010004f2 []) (lf 0xcca3200732 [])) (lf 0x94b40006b2 [])) (nd (lf 0x94c2000572 []) (lf 0x94041006e2 []))) (nd (nd (lf 0x55210004f2 []) (lf 0x94e2100572 [])) (nd (lf 0x50040006e2 []) (lf 0x54841005b2 []))))) (nd (nd (nd (nd (nd (lf 0x94810005b2 []) (lf 0x55032004f2 [])) (lf 0x94740004f2 [])) (nd (lf 0x94420005d2 []) (lf 0x54041006e2 []))) (nd (nd (lf 0xc4210007c2 []) (lf 0xc862100792 [])) (nd (lf 0x55220004f2 []) (lf 0x94041005e2 [])))) (nd (nd (nd (nd (lf 0x14910005b2 []) (lf 0x54c4200572 [])) (lf 0x94b40005b2 [])) (nd (lf 0x95020004f2 []) (lf 0x94441004f2 []))) (nd (nd (lf 0x15310004f2 []) (lf 0x94f2100572 [])) (nd (lf 0xd4140006e2 []) (lf 0x54241004f2 [])))))) (nd (nd (nd (nd (nd (nd (lf 0x54810005b2 []) (lf 0x4c83200732 [])) (lf 0x55240004f2 [])) (nd (lf 0x54420005d2 []) (lf 0x54041004e2 []))) (nd (nd (lf 0xd5110004f2 []) (lf 0xd5121004f2 [])) (nd (lf 0xc8220007a2 []) (lf 0x54041005e2 [])))) (nd (nd (nd (nd (lf 0x50110006e2 []) (lf 0x50842006b2 [])) (lf 0x54b40005b2 [])) (nd (lf 0x55020004f2 []) (lf 0x94441006d2 []))) (nd (nd (lf 0x95210004f2 []) (lf 0x54f2100572 [])) (nd (lf 0x95040004f2 []) (lf 0x94841005b2 []))))) (nd (nd (nd (nd (nd (lf 0x55010004f2 []) (lf 0x95032004f2 [])) (lf 0x54b40006b2 [])) (nd (lf 0x54c2000572 []) (lf 0x54041004f2 []))) (nd (nd (lf 0x50210006e2 []) (lf 0x54e2100572 [])) (nd (lf 0x95220004f2 []) (lf 0x50441006d2 [])))) (nd (nd (nd (nd (lf 0xd4910005b2 []) (lf 0x94c4200572 [])) (lf 0x4842100792 [])) (nd (lf 0x14d2000572 []) (lf 0x54841006b2 []))) (nd (nd (lf 0xd5310004f2 []) (lf 0x55321004f2 [])) (nd (lf 0x14540004f2 []) (lf 0x94641004f2 []))))))
def F3M4 : BST := (BN 214686185 768 (BN 190987645 1280 (BN 171063795 256 (BN 162815890 1792 (BL 90388721 128) BE) (BL 184776491 384)) (BN 212670877 0 (BL 195724864 1024) (BL 213914581 897))) (BN 288467323 1152 (BN 242595069 896 (BN 234683682 640 (BL 217408818 512) BE) (BL 272598723 1664)) (BN 306229096 1408 (BL 300268558 1025) (BL 306759573 1536))))
def F3T5 : BTree NodeData := nd (nd (nd (nd (nd (lf 0x10003f1 []) (lf 0x221003f1 [])) (nd (lf 0x40003f1 []) (lf 0x32003f1 []))) (nd (nd (lf 0x20003f1 []) (lf 0x141003f1 [])) (nd (lf 0x340002f1 []) (lf 0x142003f1 [])))) (nd (nd (nd (lf 0x210003f1 []) (lf 0x41002f1 [])) (nd (lf 0x140003f1 []) (lf 0x232003f1 []))) (nd (nd (lf 0x220003f1 []) (lf 0x241003f1 [])) (nd (lf 0x21003f1 []) (lf 0x342003f1 []))))) (nd (nd (nd (nd (lf 0x110003f1 []) (lf 0x321003f1 [])) (nd (lf 0x140002f1 []) (lf 0x132003f1 []))) (nd (nd (lf 0x120003f1 []) (lf 0x241002f1 [])) (nd (lf 0x340003f1 []) (lf 0x242003f1 [])))) (nd (nd (nd (lf 0x310003f1 []) (lf 0x41003f1 [])) (nd (lf 0x240003f1 []) (lf 0x42003f1 []))) (nd (nd (lf 0x320003f1 []) (lf 0x341003f1 [])) (lf 0x121003f1 []))))
def F3M5 : BST := (BN 285693859 4992 (BN 239803616 8832 (BN 193650435 2816 (BN 183144852 4224 (BN 179506139 6528 (BN 178177966 1536 (BL 171063795 6272) BE) (BN 181999620 3584 (BL 179934457 5376) BE)) (BN 190444481 6016 (BN 188569006 640 (BL 188007745 3968) BE) (BL 192498908 4352))) (BN 218030212 384 (BN 203045300 8192 (BN 201887484 4864 (BL 193721802 2304) BE) (BN 214425181 512 (BL 206671378 1024) BE)) (BN 235845608 2688 (BN 231710989 6144 (BL 222315883 6784) BE) (BL 238884476 7552)))) (BN 263286675 1792 (BN 248667089 1408 (BN 242658012 8576 (BN 241823867 6912 (BL 240926461 4608) BE) (BN 248264452 1920 (BL 247920663 7296) BE)) (BN 255984493 7936 (BN 254610392 769 (BL 254598989 6400) BE) (BL 257620457 8064))) (BN 275603200 7808 (BN 271981262 3328 (BN 266840303 2176 (BL 263666461 8704) BE) (BL 275108178 4737)) (BN 282281526 7168 (BN 280665185 1152 (BL 277071817 896) BE) (BL 284988959 2432))))) (BN 318361045 256 (BN 296874772 5120 (BN 290598353 3840 (BN 287374503 4736 (BN 286351329 4096 (BL 286040170 0) BE) (BN 290095997 2944 (BL 289981108 3712) BE)) (BN 294035243 8320 (BN 293792917 7681 (BL 291275780 257) BE) (BL 295479698 5760))) (BN 301688903 8448 (BN 300066806 5504 (BN 299411108 5248 (BL 298375946 1664) BE) (BN 301317126 3456 (BL 300471243 7041) BE)) (BN 311790527 1280 (BN 311239813 128 (BL 308172094 9216) BE) (BL 314147155 4481)))) (BN 347912607 897 (BN 326413480 4480 (BN 322883576 5888 (BN 322473405 7680 (BL 320887595 768) BE) (BN 326084661 8960 (BL 324443952 9088) BE)) (BN 340675345 2560 (BN 329151731 7040 (BL 329034573 2048) BE) (BL 341351403 7424))) (BN 379304195 3072 (BN 362662881 5632 (BN 361119174 129 (BL 348029729 6656) BE) (BL 375119427 3200)) (BN 386825220 7169 (BN 380449703 4865 (BL 380146894 7809) BE) (BL 419488680 4609))))))
def F3T6 : BTree NodeData := lf 0x1f0 []
def F3M6 : BST := (BN 324906712 256 (BN 277361623 2177 (BN 257620457 2304 (BN 252151608 3328 (BN 241823867 2688 (BL 183144852 1152) BE) (BN 255754696 1408 (BL 253179684 1793) BE)) (BN 258556462 2048 (BN 258290634 3457 (BL 258239243 1024) BE) (BN 264808629 128 (BL 260001720 1280) BE))) (BN 310757002 3712 (BN 291327639 512 (BN 289981108 1536 (BL 289495050 3072) BE) (BN 307502919 769 (BL 293289554 3456) BE)) (BN 318680735 2816 (BN 318082065 3200 (BL 315206742 2944) BE) (BL 320668939 2049)))) (BN 348352118 3713 (BN 334477325 2432 (BN 331249461 768 (BN 330399036 1921 (BL 325056725 3329) BE) (BN 333527047 2176 (BL 332476804 3584) BE)) (BN 339174669 3585 (BN 338720281 641 (BL 335249328 2560) BE) (BL 341581755 1792))) (BN 363926363 513 (BN 356261156 1920 (BN 355255152 640 (BL 349311468 384) BE) (BN 362447697 897 (BL 361418184 896) BE)) (BN 383377834 3840 (BN 367429849 3841 (BL 366837976 1664) BE) (BL 383659194 0)))))
def F3L : Nat → Option (BTree NodeData) | 3 => some F3T3 | 4 => some F3T4 | 5 => some F3T5 | 6 => some F3T6 | _ => none
def F3M : Nat → BST | 4 => F3M4 | 5 => F3M5 | 6 => F3M6 | _ => BE
def tF4 : Sig := 0xfcf8ece8fcf8ece8#64
def F4P : List Row := mkRows [3,5,3,6,10,5,6,20,10,11,13,13,14,28,20,19,21,19,22,26,26,28,27,29]
def F4N : List Row := mkRows [1,1,2,2,2,4,4,4,8,9,9,12,12,12,16,17,17,18,18,18,24,24,25,25]
def F4R : List (Nat × Nat) := [(12815911,12682755),(6198109,917532),(10845418,14560),(16269072,15744768),(16769152,16760832)]
def F4A : List (List Nat) := [[0,1,2,3,4,5],[0,2,1,4,3,5]]
def F4C : List CutSpec := [⟨24,0,4,1,0,[0,1,2,3,4,5],0xff000000ff#64⟩]
def F4T5 : BTree NodeData := lf 0x1f0 [0x1]
def F4L : Nat → Option (BTree NodeData) | 5 => some F4T5 | _ => none
def F4M : Nat → BST | _ => BE
def tRt : Sig := 0xeee0eac0eca0a880#64
def RtP : List Row := mkRows [7,11,7,13,21,7,38,11,13,41,11,26,13,15,30,46,21,26,23,27,21,23,30,54,26,27,29,57,29,30,41,38,39,43,38,39,45,53,41,43,46,58,45,46,53,57,54,58,55,59,53,54,57,58,61,62]
def RtN : List Row := mkRows [3,3,5,5,5,6,6,9,9,9,10,10,12,14,14,14,17,18,19,19,20,22,22,22,24,25,25,25,28,28,33,34,35,35,36,37,37,37,40,42,42,42,44,44,49,49,50,50,51,51,52,52,56,56,60,60]
def RtR : List (Nat × Nat) := [(24546577196332991,897456200811423),(48356038808628455,1059394501405795),(57804889836089725,57434347907641468),(68310262977593226,67571312775724928),(72042339387787280,72040002925559808),(72057593106825792,72057592964186112)]
def RtA : List (List Nat) := [[0,1,2,3,4,5],[0,1,3,2,5,4]]
def RtC : List CutSpec := [⟨0,4,7,5,0,[0,1,5,2,3,4],0xf0f0f0f0f0f0f0f0#64⟩,⟨48,1,4,1,0,[3,0,1,2,4,5],0xaaaa#64⟩,⟨0,8,7,5,0,[0,1,2,5,4,3],0xff00ff00ff00ff00#64⟩,⟨0,16,7,4,0,[0,1,2,3,5,4],0xffff0000ffff0000#64⟩,⟨0,32,7,4,0,[0,1,3,2,4,5],0xffffffff00000000#64⟩,⟨0,1,6,6,0,[5,0,1,2,3,4],0xaaaaaaaaaaaaaaaa#64⟩,⟨32,0,7,3,0,[0,1,3,2,4,5],0xffffffff#64⟩,⟨16,0,7,3,0,[0,1,2,3,5,4],0xffff0000ffff#64⟩]
def RtT4 : BTree NodeData := nd (nd (nd (lf2 0xa0c624401006345 0x376 []) (lf2 0xe137644010070c5 0x385 [])) (nd (lf2 0xdd96444010070c5 0x395 []) (lf2 0xa0663cc42004355 0x197 []))) (nd (nd (lf2 0x5956444010070c5 0x376 []) (lf2 0xc4210c02005b05 0x196 [])) (lf2 0xa0b764401005345 0x293 []))
def RtT5 : BTree NodeData := nd (nd (nd (nd (nd (nd (nd (lf 0xdd83244010033c4 [0xb01]) (lf 0xa02710cb10027c4 [])) (nd (lf 0x5d2731881003274 []) (lf 0x5967118c20031d4 []))) (nd (nd (lf 0xdd96444010032e4 []) (lf 0x596731842003174 [])) (nd (lf 0x61e6518810021f4 []) (lf 0x9c965d8321031b4 [])))) (nd (nd (nd (lf 0xdd96444010036c4 [0x2]) (lf 0xe1d610842002b94 [])) (nd (lf 0x992731881003274 []) (lf 0xe1d6018021023e4 [0xe01]))) (nd (nd (lf 0x5d67018810031e4 []) (lf 0x9d17118c20032d4 [])) (nd (lf 0x61c62c4210027c4 [0xb01]) (lf 0x61e6518f21021f4 []))))) (nd (nd (nd (nd (lf 0xdda6244010033c4 []) (lf 0x618310842002b94 [])) (nd (lf 0x5d57418810030f4 []) (lf 0x61e6518c20021f4 []))) (nd (nd (lf 0x98a7008410033a4 []) (lf 0x1cb7458420032b4 [])) (nd (lf 0x219710c910023d4 []) (lf 0x5d57418f21030f4 [])))) (nd (nd (nd (lf 0xe137644010036c4 [0x2]) (lf 0x98e72cc42003334 [])) (nd (lf 0xe1d6418810022f4 []) (lf 0x9ca7118c2103394 []))) (nd (nd (lf 0x5d1731881003274 []) (lf 0x5d57418c20030f4 [])) (lf 0x5d57498210030f4 [0xc06]))))) (nd (nd (nd (nd (nd (lf 0xdd86244010033c4 [0xb040b030002,0xb05]) (lf 0x61c210c020027a4 [])) (nd (lf 0x5d6731881003174 []) (lf 0x9c96518c20031b4 []))) (nd (nd (lf 0x5956484010038e4 [0xc06]) (lf 0xe1d6518420021f4 [])) (nd (lf 0x201710c910027c4 []) (lf 0x9c97118f2103394 [])))) (nd (nd (nd (lf 0xa0b7644010033c4 [0x70307010002,0x7050704]) (lf 0x995610842003994 [])) (nd (lf 0x996731881003174 []) (lf 0x61b31c842102b94 []))) (nd (nd (lf 0x5d27118810032d4 []) (lf 0x9d27118c20032d4 [])) (nd (lf 0xe1176c4210036c4 []) (lf 0xe1d6118432023d4 [0xe01]))))) (nd (nd (nd (nd (lf 0x595644401003cc4 []) (lf 0xe11610842003a94 [])) (nd (lf 0x5d67418810030f4 []) (lf 0x98e720c72003334 []))) (nd (nd (lf 0xa08760c810023b4 []) (lf 0x9c97118c2003394 [])) (nd (lf 0x604731891002b94 []) (lf 0x9c96518f21031b4 [])))) (nd (nd (nd (lf 0xddb2144010033c4 [0xb050b07]) (lf 0x5967018420031e4 [])) (nd (lf 0x9c16518810031e4 []) (lf 0x61e6518321021f4 []))) (nd (nd (lf 0x5d5731881003174 []) (lf 0x5957118c20031d4 [])) (lf 0x98a70c8610033a4 [])))))) (nd (nd (nd (nd (nd (nd (lf 0xa0c624401002f44 []) (lf 0xc4210c02003f04 [])) (nd (lf 0x9d2731881003274 []) (lf 0x9967118c20031d4 []))) (nd (nd (lf 0xe137644010032e4 []) (lf 0x996731842003174 [])) (nd (lf 0x18a70c8510033a4 []) (lf 0x98e72cc72103334 [])))) (nd (nd (nd (lf 0x20b7644010033c4 [0x701]) (lf 0x595610842003994 [])) (nd (lf 0x596731881003174 []) (lf 0x61c31c842102794 []))) (nd (nd (lf 0x5ce711881003354 []) (lf 0x5d27118c20032d4 [])) (nd (lf 0x5da62c4210033c4 []) (lf 0xe1d6018032023e4 [0xe01]))))) (nd (nd (nd (nd (lf 0x5956444010038c4 [0xc06]) (lf 0x211610842003a94 [])) (nd (lf 0x9d57418810030f4 []) (lf 0xa02720c720027a4 []))) (nd (nd (lf 0xa04760c810023d4 []) (lf 0x9ca7018c20033a4 [])) (nd (lf 0x18a710c91003394 []) (lf 0x9d57418f21030f4 [])))) (nd (nd (nd (lf 0xdd82144010033c4 []) (lf 0xa0663cc42002b54 [])) (nd (lf 0x61e6418810022f4 []) (lf 0xe1d6018321023e4 [0xe01]))) (nd (nd (lf 0x9d1731881003274 []) (lf 0x9d57418c20030f4 [])) (lf 0x604620861002b94 []))))) (nd (nd (nd (nd (nd (lf 0xa1c6244010027c4 [0xb01]) (lf 0x98e720c02003334 [])) (nd (lf 0x9d6731881003174 []) (lf 0xe1d6518c20021f4 []))) (nd (nd (lf 0x98a710801003394 []) (lf 0x61e6518420021f4 [])) (nd (lf 0x189710c91003394 []) (lf 0x5d67218f21031b4 [])))) (nd (nd (nd (lf 0xe137644010032c4 [0x2]) (lf 0xe1d6108420023b4 [])) (nd (lf 0x9c56418810032d4 []) (lf 0x98e720c42103334 []))) (nd (nd (lf 0x5ce721881003334 []) (lf 0x5d67218c20031b4 [])) (lf 0x989710821003394 [])))) (nd (nd (nd (nd (lf 0xdd96444010032c4 [0x2]) (lf 0xe1d610842003394 [])) (nd (lf 0x592731881003274 []) (lf 0x606630c72002b54 []))) (nd (nd (lf 0x9c67018810033c4 []) (lf 0x5d17118c20032d4 [])) (nd (lf 0x5d862c4210033c4 [0xb050b07]) (lf 0xe1d6518f21021f4 [])))) (nd (nd (nd (lf 0x5956444010038e4 []) (lf 0xe1d6118420023d4 [0xe01])) (nd (lf 0xe1d6518810021f4 []) (lf 0x59673d832103174 []))) (nd (nd (lf 0x9d5731881003174 []) (lf 0x9957118c20031d4 [])) (lf 0x5c67018a10033c4 []))))))
def RtM5 : BST := (BN 283267132 128 (BN 256803769 384 (BN 244941916 0 (BL 155572674 641) BE) (BL 261694355 768)) (BN 324431706 512 (BN 314463885 257 (BL 293234953 256) BE) (BL 341745027 640)))
def RtT6 : BTree NodeData := nd (nd (nd (nd (nd (nd (nd (nd (nd (lf 0x324401001fc3 [0x301]) (lf 0x27098432013f3 [])) (lf 0x2610842001f93 [])) (nd (lf 0x2710c910017d3 []) (lf 0x3609802101be3 [0x601]))) (nd (nd (lf 0x1731881001b73 []) (lf 0x17118c20013f3 [])) (nd (lf 0x27018a10013f3 [0x40008]) (lf 0x273d832101773 [0x20601])))) (nd (nd (nd (lf 0x2620801001bb3 [0x1]) (lf 0x7358420013f3 [0x303])) (nd (lf 0x176c4210017e3 [0x6]) (lf 0x27118c21013f3 []))) (nd (nd (lf 0x16598810019f3 []) (lf 0x2720c720017b3 [])) (nd (lf 0x17598b10019f3 [0x7]) (lf 0x27098f21013f3 [0x50007]))))) (nd (nd (nd (nd (lf 0x37144010017e3 [0x6]) (lf 0x176cc420013f3 [])) (nd (lf 0x2731891001bb3 [0x303]) (lf 0x2720c421017b3 [0x1]))) (nd (nd (lf 0x2731881001773 []) (lf 0x17118c20017d3 [0x5030601])) (nd (lf 0x27008710017e3 [0x501]) (lf 0x17118f2101bd3 [0x1])))) (nd (nd (nd (lf 0x1760c810013f3 [0x501]) (lf 0x26598420019f3 [])) (nd (lf 0x17608610013f3 [0x50002]) (lf 0x16558321019f3 []))) (nd (nd (lf 0x630851001b73 [0x501]) (lf 0x17598720019f3 [0x7])) (nd (lf 0x176cc020017e3 [0x6]) (lf 0x17198032013f3 [0x500040002])))))) (nd (nd (nd (nd (nd (lf 0x37644010013c3 [0x70307010002]) (lf 0x2760c420013f3 [0x50007])) (nd (lf 0x2760c910013f3 [0x501]) (lf 0x331c842101f93 []))) (nd (nd (lf 0x1741881001af3 [0x8]) (lf 0x27218c2001bb3 [0x1])) (nd (lf 0x27318a10013f3 []) (lf 0x174cc72101ed3 [0x4030601])))) (nd (nd (nd (lf 0x2620841001bb3 [0x1]) (lf 0x26558420019f3 [0x5040002])) (nd (lf 0x37608210013f3 [0x400030002,0x5]) (lf 0x1601832101be3 [0x601]))) (nd (nd (lf 0x1655901001cf3 [0x2]) (lf 0x176cc720013f3 [0x50007])) (nd (lf 0x2740c02001ee3 [0x4030601]) (lf 0x17118032017d3 [0x601]))))) (nd (nd (nd (nd (lf 0x1648401001ee3 [0x406]) (lf 0x1611842001bd3 [0x50405030601])) (nd (lf 0x262c421001fc3 [0x301]) (lf 0x176cc421017d3 []))) (nd (nd (lf 0x26518810019f3 [0x50405080503]) (lf 0x17198c20013f3 [0x50007])) (nd (lf 0x2710cb10017d3 []) (lf 0x27418f2101af3 [0x20004])))) (nd (nd (nd (lf 0x27018810013f3 []) (lf 0x27018c2001be3 [0x1])) (nd (lf 0x1760ca10013f3 []) (lf 0x3609832101be3 [0x601]))) (nd (nd (lf 0x63c851001b73 [0x50505070501]) (lf 0x27118021017d3 [0x1])) (nd (lf 0x3310842001f93 []) (lf 0x1611843201bd3 [0x601]))))))) (nd (nd (nd (nd (nd (nd (nd (lf 0x2624401001fc3 [0x301]) (lf 0x3619843201bd3 [0x601])) (lf 0x2650842001db3 [0x406])) (nd (lf 0x3650c910019f3 [0x501]) (lf 0x270c8421017b3 []))) (nd (nd (lf 0x2731881001b73 [0x3]) (lf 0x27118c2001bd3 [])) (nd (lf 0x17118a10013f3 [0x40002]) (lf 0x175d8321015f3 [0x105])))) (nd (nd (nd (lf 0x27298010013f3 []) (lf 0x3745842001af3 [0x8])) (nd (lf 0x27108210017d3 [0x501]) (lf 0x27118c21017d3 [0x1]))) (nd (nd (lf 0x2605901001af3 [0x206]) (lf 0x1760c720013f3 [])) (nd (lf 0x2720c02001fa3 [0x1]) (lf 0x26598f21019f3 []))))) (nd (nd (nd (nd (lf 0x37644010013e3 [0x70307010002]) (lf 0x376cc420013f3 [0x40002])) (nd (lf 0x32c421001fc3 [0x301]) (lf 0x274cc42101ed3 []))) (nd (nd (lf 0x2641881001af3 [0x50505030507]) (lf 0x16518c20019f3 [0x5040508])) (nd (lf 0x176c8710013f3 [0x40008]) (lf 0x27218f2101bb3 [0x1])))) (nd (nd (nd (lf 0x3760c810013f3 [0x501]) (lf 0x165d8420019f3 [])) (nd (lf 0x262c861001bb3 [0x1]) (lf 0x1749832101af3 [0x8]))) (nd (nd (lf 0x270c8510017e3 [0x501]) (lf 0x27198f20013f3 [])) (nd (lf 0x2700842001fa3 [0x6]) (lf 0x3609803201be3 [0x601])))))) (nd (nd (nd (nd (nd (lf 0x214401001fc3 []) (lf 0x272cc420017b3 [0x6050006])) (nd (lf 0x3711891001bb3 [0x3050307]) (lf 0x275c842101db3 [0x401]))) (nd (nd (lf 0x17518810019f3 [0x7]) (lf 0x27418c2001af3 [0x20004])) (nd (lf 0x27518a10019f3 [0x5]) (lf 0x272cc721017b3 [0x6050001])))) (nd (nd (nd (lf 0x176c8410013f3 [0x50007]) (lf 0x3619842001bd3 [0x601])) (nd (lf 0x1749821001af3 [0x2]) (lf 0x16518321019f3 [0x2]))) (nd (nd (lf 0x2655901001cf3 [0x3050002]) (lf 0x7358720013f3 [])) (nd (lf 0x21cc02001fa3 []) (lf 0x27218032017b3 [0x1]))))) (nd (nd (nd (nd (lf 0x17108010017d3 [0x6040501]) (lf 0x16518420019f3 [0x50405080503])) (nd (lf 0x21c421001fc3 []) (lf 0x27018c21013f3 []))) (nd (nd (lf 0x1649881001af3 []) (lf 0x16598c20019f3 [])) (nd (lf 0x3760cb10013f3 [0x500040002]) (lf 0x16518f21019f3 [0x5040508])))) (nd (nd (nd (lf 0x27118810013f3 []) (lf 0x17118c20013d3 [])) (nd (lf 0x3760ca10013f3 []) (lf 0x26598321019f3 [0x5040508]))) (nd (nd (lf 0x175c8510015f3 [0x105]) (lf 0x27618021013f3 [])) (nd (lf 0x1610842001f93 []) (lf 0x27618432013f3 [0x500040002])))))))) (nd (nd (nd (nd (nd (nd (nd (nd (lf 0x624401001fc3 [0x30303010002,0x3050304]) (lf 0x27198432013f3 [])) (lf 0x1650842001db3 [0x406])) (nd (lf 0x620c91001bb3 [0x3]) (lf 0x271d8021017d3 [0x60001]))) (nd (nd (lf 0x2731881001373 []) (lf 0x27118c20013d3 [])) (nd (lf 0x17118a1001bd3 [0x1]) (lf 0x165d8321019f3 [0x50405080503])))) (nd (nd (nd (lf 0x37608010013f3 [0x50007]) (lf 0x745842001af3 [0x20004])) (nd (lf 0x17108210017d3 [0x6]) (lf 0x27218c2101bb3 [0x1]))) (nd (nd (lf 0x26598810019f3 []) (lf 0x2630c72001b73 [0x6])) (nd (lf 0x210c02001fa3 []) (lf 0x16598f21019f3 []))))) (nd (nd (nd (nd (lf 0x1644401001ee3 []) (lf 0x276cc420013f3 [0x50007])) (nd (lf 0x27318910013f3 [0x303]) (lf 0x174cc42101ed3 []))) (nd (nd (lf 0x1641881001af3 [0x50505030507]) (lf 0x27118c20017d3 [0x601])) (nd (lf 0x2620871001bb3 [0x60001]) (lf 0x17118f21013f3 [])))) (nd (nd (nd (lf 0x2760c810013f3 [0x500040002]) (lf 0x270d8420017e3 [0x1])) (nd (lf 0x270c8610017e3 [0x6]) (lf 0x27398321013f3 []))) (nd (nd (lf 0x27608510013f3 [0x1]) (lf 0x17198f20013f3 [0x50002])) (nd (lf 0x1700842001fa3 []) (lf 0x27198032013f3 [])))))) (nd (nd (nd (nd (nd (lf 0x37644010017c3 [0x70307010002]) (lf 0x3760c420013f3 [0x503])) (nd (lf 0x1711891001bb3 [0x30403080101]) (lf 0x175c842101db3 [0x401]))) (nd (nd (lf 0x2741881001af3 [0x20004]) (lf 0x17418c2001af3 [0x8])) (nd (lf 0x17518a10019f3 [0x7]) (lf 0x274cc72101ed3 [0x4030601])))) (nd (nd (nd (lf 0x165c8410019f3 [0x205]) (lf 0x27398420013f3 [0x400080303])) (nd (lf 0x27298210013f3 []) (lf 0x17118321017d3 [0x1]))) (nd (nd (lf 0x26559010018f3 []) (lf 0x376cc720013f3 [0x40008])) (nd (lf 0x2720c020017b3 [0x6050001]) (lf 0x27118032017d3 [0x601]))))) (nd (nd (nd (nd (lf 0x2648401001ee3 [0x406]) (lf 0x2731842001773 [0x601])) (nd (lf 0x176c4210017c3 [0x70307010002]) (lf 0x176cc421013f3 [0x50007]))) (nd (nd (lf 0x27398810013f3 [0x303]) (lf 0x27198c20013f3 [0x40008])) (nd (lf 0x1760cb10013f3 []) (lf 0x17118f21017d3 [0x1])))) (nd (nd (nd (lf 0x2711881001bd3 [0x1]) (lf 0x27018c20013f3 [])) (nd (lf 0x2760ca10013f3 []) (lf 0x16598321019f3 [0x5040508]))) (nd (nd (lf 0x365c8510019f3 [0x205]) (lf 0x2731802101773 [0x601])) (nd (lf 0x1610842001b93 []) (lf 0x27218432017b3 [0x1]))))))) (nd (nd (nd (nd (nd (nd (nd (lf 0x1644401001ec3 [0x2]) (lf 0x272d8432017b3 [0x1])) (lf 0x1760c420013f3 [0x400080503])) (nd (lf 0x760c910013f3 [0x501]) (lf 0x31c842101f93 []))) (nd (nd (lf 0x27318810013f3 []) (lf 0x27118c20013f3 [])) (nd (lf 0x27218a1001bb3 [0x1]) (lf 0x272cc72101f93 [0x1])))) (nd (nd (nd (lf 0x27008410017e3 [0x60605]) (lf 0x16558420019f3 [0x5040002])) (nd (lf 0x2620821001bb3 [0x1]) (lf 0x27098c21013f3 [0x50007]))) (nd (nd (lf 0x16559010018f3 [0x606]) (lf 0x3760c720013f3 [0x50007])) (nd (lf 0x1740c02001ee3 [0x4030601]) (lf 0x1601803201be3 [0x601]))))) (nd (nd (nd (nd (lf 0x37644010017e3 [0x2]) (lf 0x27018420017e3 [0x1])) (nd (lf 0x62c421001fc3 [0x30503070301]) (lf 0x176cc42101bd3 []))) (nd (nd (lf 0x16518810019f3 [0x50405080503]) (lf 0x26518c20019f3 [0x5040508])) (nd (lf 0x1710cb10017d3 []) (lf 0x17418f2101af3 [0x8])))) (nd (nd (nd (lf 0x2701881001be3 [0x1]) (lf 0x265d8420019f3 [])) (nd (lf 0x760ca10013f3 [0x500040002]) (lf 0x2749832101af3 [0x4]))) (nd (nd (lf 0x62c851001bb3 [0x50500010002]) (lf 0x1601802101be3 [0x5050601])) (nd (lf 0x310842001f93 []) (lf 0x272d8032017b3 [0x60001])))))) (nd (nd (nd (nd (nd (lf 0x3214401001fc3 [0x3050307]) (lf 0x263cc42001b73 [0x504])) (nd (lf 0x731891001bb3 [0x303]) (lf 0x2720c42101f93 [0x1]))) (nd (nd (lf 0x27518810019f3 [0x20005]) (lf 0x27018c20017e3 [0x1])) (nd (lf 0x27398a10013f3 []) (lf 0x27018f21013f3 [])))) (nd (nd (nd (lf 0x760c810013f3 [0x500040002]) (lf 0x16598420019f3 [])) (nd (lf 0x620861001bb3 [0x6]) (lf 0x26518321019f3 []))) (nd (nd (lf 0x620851001bb3 [0x101]) (lf 0x27398720013f3 [])) (nd (lf 0x165cc02001de3 []) (lf 0x27098032013f3 [0x500040002]))))) (nd (nd (nd (nd (lf 0x27108010017d3 [0x60604]) (lf 0x26518420019f3 [0x50405080503])) (nd (lf 0x321c421001fc3 [0x3050307]) (lf 0x27118c2101bd3 [0x1]))) (nd (nd (lf 0x2649881001af3 []) (lf 0x26598c20019f3 [])) (nd (lf 0x27398b10013f3 []) (lf 0x26518f21019f3 [0x5040508])))) (nd (nd (nd (lf 0x2721881001bb3 [0x1]) (lf 0x17118c2001bd3 [])) (nd (lf 0x27018a1001be3 [0x1]) (lf 0x171d8321017d3 [0x60001]))) (nd (nd (lf 0x1710c910017d3 []) (lf 0x27398021013f3 [])) (nd (lf 0x1610842001bb3 []) (lf 0x7058432013f3 [0x500040002]))))))))
def RtM6 : BST := (BN 316179051 897 (BN 279623686 4096 (BN 248359897 1793 (BN 221192130 11392 (BN 210330152 13184 (BN 197407817 9856 (BN 189028486 896 (BL 170079411 5504) BE) (BL 199401846 3328)) (BN 216564034 15616 (BN 213894848 11136 (BL 211640815 3200) BE) (BL 220225239 1408))) (BN 224867893 11776 (BN 223919362 640 (BN 223520381 7168 (BL 222736190 6400) BE) (BL 224177958 1665)) (BN 241639137 8704 (BN 235169705 1153 (BL 229311849 7297) BE) (BL 246696220 5120)))) (BN 270027634 10112 (BN 260814297 8448 (BN 259208847 2944 (BN 257681771 1152 (BL 250301251 4992) BE) (BL 260493324 0)) (BN 266209963 3712 (BN 265271660 3584 (BL 263999358 6785) BE) (BL 266710052 513))) (BN 272773410 13824 (BN 270797462 10496 (BN 270635835 12672 (BL 270410244 2432) BE) (BL 272659775 15488)) (BN 278276917 15360 (BN 278244965 14977 (BL 277685948 12544) BE) (BL 278425315 13952))))) (BN 292856708 12032 (BN 287551874 8832 (BN 283145996 11649 (BN 281265706 14592 (BN 280693725 6656 (BL 280561989 4224) BE) (BL 281745559 6144)) (BN 284798474 5760 (BN 284198033 12800 (BL 283213170 2817) BE) (BL 286005031 11008))) (BN 291550196 15104 (BN 289864063 9216 (BN 288126168 13441 (BL 287991007 2688) BE) (BL 290563847 13440)) (BN 292006170 6529 (BN 291877610 10880 (BL 291849453 14080) BE) (BL 292071664 2048)))) (BN 307870649 5376 (BN 296206257 2816 (BN 295253314 11904 (BN 294189820 7424 (BL 293849323 257) BE) (BL 295376153 10240)) (BN 302267617 9600 (BN 300153990 12288 (BL 296978076 11648) BE) (BL 304525321 1792))) (BN 312580029 1664 (BN 312141359 7552 (BN 312076371 8960 (BL 308585712 7808) BE) (BL 312148836 11137)) (BN 314745786 13568 (BL 313198197 5632) (BL 316135676 7296)))))) (BN 352942302 1536 (BN 330276561 6784 (BN 323268417 2176 (BN 319446118 11393 (BN 318165789 9088 (BN 316615083 11264 (BL 316587518 1281) BE) (BL 318311209 128)) (BN 321538386 7680 (BN 320748695 9344 (BL 320392624 13825) BE) (BL 321745549 1024))) (BN 326146872 1409 (BN 325080901 14464 (BN 323912365 11520 (BL 323535892 14721) BE) (BL 326032745 12160)) (BN 328552190 10368 (BN 327588128 11905 (BL 326962540 1920) BE) (BL 328592159 9984)))) (BN 338081558 14848 (BN 333432935 7041 (BN 332932752 14976 (BN 332715499 13696 (BL 332373313 8320) BE) (BL 333330027 12416)) (BN 336117186 7040 (BN 333647782 10752 (BL 333504953 256) BE) (BL 336280058 3456))) (BN 347523062 512 (BN 342895432 8064 (BN 342872670 9728 (BL 339626567 14720) BE) (BL 346530912 4736)) (BN 349845133 1280 (BL 349734092 12928) (BL 350639189 6912))))) (BN 378250441 15232 (BN 369073343 14208 (BN 358283373 6528 (BN 356636425 768 (BN 355256179 8576 (BL 353924732 9472) BE) (BL 358265991 10624)) (BN 363028788 7936 (BN 360279354 14593 (BL 358769881 3968) BE) (BL 368567863 14336))) (BN 370471902 4864 (BN 370406818 8192 (BN 370358417 6016 (BL 369533599 4608) BE) (BL 370426939 11009)) (BN 376299518 10881 (BN 373121907 4480 (BL 372082750 12929) BE) (BL 377451816 5248)))) (BN 396942724 6272 (BN 383900217 13056 (BN 382534257 11265 (BN 381772568 3840 (BL 380998328 13312) BE) (BL 383848090 2560)) (BN 393086901 384 (BN 389831539 11521 (BL 387060623 2304) BE) (BL 396124594 4352))) (BN 429190050 2177 (BN 412312324 8449 (BN 410667822 5888 (BL 400111453 7425) BE) (BL 419222229 2049)) (BN 448896114 1025 (BL 429340600 3072) (BL 458863935 1537)))))))
def RtT7 : BTree NodeData := nd (nd (nd (nd (nd (nd (nd (nd (lf 0x4401000fc2 [0x30303010002]) (lf 0x98f2100bf2 [0x20100020103,0x50304])) (lf 0x90b1000ff2 [0x104])) (nd (lf 0x1891000bb2 [0x10103030002]) (lf 0x5872000bf2 [0x302010002]))) (nd (nd (nd (lf 0x9881000ff2 [0x101]) (lf 0x9843200bf2 [0x20300020201,0x50004])) (lf 0x5842000ff2 [0x10400020201])) (nd (lf 0xca1000ff2 [0x101]) (lf 0xcc42100ff2 [0x10801030201,0x104])))) (nd (nd (nd (nd (lf 0xc841000ff2 [0x20701070101,0x10502040208]) (lf 0x5803200ff2 [0x60201])) (lf 0xc02000ff2 [0x302010002,0x2050104])) (nd (lf 0xc421000fe2 [0x30303010002]) (lf 0x9802100bf2 [0x30500020201,0x40003]))) (nd (nd (lf 0xd901000bf2 [0x4]) (lf 0x59420009f2 [0x5])) (nd (lf 0x5921000ff2 [0x104]) (lf 0x9832100bf2 [0x400020201,0x50003]))))) (nd (nd (nd (nd (nd (lf 0x801000ff2 [0x20400020101,0x2050105]) (lf 0x99721009f2 [0x7])) (lf 0x4402000ff2 [0x6])) (nd (lf 0x1911000af2 [0x8]) (lf 0x5932000bf2 [0x4]))) (nd (nd (lf 0x5901000bf2 [0x4]) (lf 0x18c2000bf2 [0x500040002,0x1030201])) (nd (lf 0x98a1000bf2 [0x300020101,0x50004]) (lf 0x98c2100ff2 [0x1030201])))) (nd (nd (nd (nd (lf 0x9081000ff2 [0x104]) (lf 0xd803200ff2 [0x60201])) (lf 0xc42000ff2 [0x10302070201,0x205])) (nd (lf 0x861000ff2 [0x101]) (lf 0xc842100fb2 [0x1]))) (nd (nd (lf 0x5051000ff2 [0x104]) (lf 0xc72000ff2 [0x601030201])) (nd (lf 0xc871000ff2 [0x10501070101]) (lf 0xcc72100fd2 [0x1030201])))))) (nd (nd (nd (nd (nd (nd (lf 0x8401000fe2 [0x6]) (lf 0x59721009f2 [0x5])) (lf 0x90f1000ff2 [0x104])) (nd (lf 0xd891000bb2 [0x1]) (lf 0x90f2000ff2 [0x104]))) (nd (nd (nd (lf 0x5901000af2 [0x4]) (lf 0xd843200ff2 [0x10801070201,0x1050104])) (lf 0x9842000ff2 [0x60201])) (nd (lf 0x18a1000bf2 [0x10100050002,0x40003]) (lf 0x18c2100ff2 [0x2010103])))) (nd (nd (nd (nd (lf 0x9041000ff2 [0x104]) (lf 0x9803200ff2 [0x60201])) (lf 0xcc02000ff2 [0x6])) (nd (lf 0x9021000ff2 [0x104]) (lf 0xd802100bf2 [0x6]))) (nd (nd (lf 0x851000ff2 [0x20302070101,0x20502040208]) (lf 0x99420009f2 [0x7])) (nd (lf 0xd921000ff2 [0x104]) (lf 0xd832100bf2 [0x6]))))) (nd (nd (nd (nd (nd (lf 0x9801000bf2 [0x300010002]) (lf 0x1803200ff2 [0x10801070201,0x601050104])) (lf 0xc802000fb2 [0x6])) (nd (lf 0xd911000bf2 [0x4]) (lf 0x5802100bf2 [0x6]))) (nd (nd (lf 0x9901000af2 [0x8]) (lf 0x98c2000bf2 [0x30400020103,0x50201])) (nd (lf 0x90e1000ff2 [0x104]) (lf 0x5832100bf2 [0x6])))) (nd (nd (nd (nd (lf 0x1881000ff2 [0x10300020101,0x1050104]) (lf 0x5843200bf2 [0x20300020201,0x50004])) (lf 0x1842000ff2 [0x10302010002,0x1050104])) (nd (lf 0x5061000ff2 [0x104]) (lf 0xc42100ff2 [0x1030201]))) (nd (nd (lf 0xc91000ff2 [0x20700060101,0x20402080003]) (lf 0x5072000ff2 [0x104])) (nd (lf 0x9071000ff2 [0x104]) (lf 0x18f2100bf2 [0x500040002,0x1030201]))))))) (nd (nd (nd (nd (nd (nd (nd (lf 0x4401000fe2 [0x30303010002]) (lf 0x98f2100ff2 [0x1030201])) (lf 0x98b1000bf2 [0x301010002,0x5])) (nd (lf 0x1891000bf2 [0x30301010002]) (lf 0x9872000bf2 [0x302010002,0x5]))) (nd (nd (nd (lf 0x90c1000ff2 [0x104]) (lf 0x9843200ff2 [0x201])) (lf 0x9842000bf2 [0x30300020201,0x50304])) (nd (lf 0x90a1000ff2 [0x104]) (lf 0x18c2100bf2 [0x500040002,0x1030201])))) (nd (nd (nd (nd (lf 0x5041000ff2 [0x104]) (lf 0x9803200bf2 [0x20300020201,0x50004])) (lf 0xcc02000fe2 [0x20101030002])) (nd (lf 0x821000ff2 [0x10500020101]) (lf 0x9802100ff2 [0x60201]))) (nd (nd (lf 0xd901000ff2 [0x104]) (lf 0x5942000df2 [0x30302010002,0x1050304])) (nd (lf 0xd921000bf2 [0x4]) (lf 0x9832100ff2 [0x10401080201,0x6]))))) (nd (nd (nd (nd (nd (lf 0x9001000ff2 [0x104]) (lf 0x9972100df2 [0x10500020201,0x3040303])) (lf 0xc402000ff2 [0x6])) (nd (lf 0xd911000af2 [0x4]) (lf 0x1802100ff2 [0x10301070201,0x10501040108]))) (nd (nd (lf 0x5901000ff2 [0x104]) (lf 0x18c2000ff2 [0x20100020103,0x1050104])) (nd (lf 0x98a1000ff2 [0x101]) (lf 0x1832100ff2 [0x10501070201,0x6])))) (nd (nd (nd (nd (lf 0x1881000bf2 [0x400030002,0x1010005]) (lf 0x1843200ff2 [0x201])) (lf 0xcc42000ff2 [0x20701030201,0x20501040108])) (nd (lf 0xc861000ff2 [0x10500020101]) (lf 0xc42100fd2 [0x1030201]))) (nd (nd (lf 0x9051000ff2 [0x104]) (lf 0xcc72000ff2 [0x10302010002,0x104])) (nd (lf 0x5071000ff2 [0x104]) (lf 0xcc72100ff2 [0x20701030201,0x20501040108])))))) (nd (nd (nd (nd (nd (nd (lf 0x8401000ff2 [0x20502040002]) (lf 0x5972100df2 [0x30301070201,0x3040308])) (lf 0x5931000bf2 [0x4])) (nd (lf 0x90d1000ff2 [0x104]) (lf 0x98f2000bf2 [0x10302010002]))) (nd (nd (lf 0x5901000ef2 [0x30303010002,0x305]) (lf 0xd842000ff2 [0x10501070201])) (nd (lf 0x18a1000ff2 [0x10501070101]) (lf 0x98c2100bf2 [0x20100020103,0x30800040305])))) (nd (nd (nd (nd (lf 0xc81000ff2 [0x20802070101,0x2050204]) (lf 0xd803200bf2 [0x6])) (lf 0x842000fb2 [0x10002])) (nd (lf 0x9821000bf2 [0x300010002,0x50004]) (lf 0xd802100ff2 [0x60201]))) (nd (nd (lf 0xc851000ff2 [0x20700020101,0x20402080203]) (lf 0x9942000df2 [0x30302010002,0x105])) (nd (lf 0x871000ff2 [0x60101]) (lf 0xd832100ff2 [0x10702010002,0x10401080103]))))) (nd (nd (nd (nd (nd (lf 0x841000ff2 [0x20700060101,0x20502040208]) (lf 0x5803200bf2 [0x6])) (lf 0xc02000fe2 [0x201030201])) (nd (lf 0xc421000fc2 [0x30303010002]) (lf 0x5802100ff2 [0x10501070201,0x6]))) (nd (nd (lf 0x9901000ef2 [0x30303010002,0x104]) (lf 0x98c2000ff2 [0x1030201])) (nd (lf 0x5921000bf2 [0x4]) (lf 0x5832100ff2 [0x2010002])))) (nd (nd (nd (nd (lf 0x9881000bf2 [0x30300020101,0x50004]) (lf 0x5843200ff2 [0x201])) (lf 0x5842000bf2 [0x30300020201,0x400050304])) (nd (lf 0x9061000ff2 [0x104]) (lf 0xcc42100fd2 [0x1030201]))) (nd (nd (lf 0x9091000ff2 [0x104]) (lf 0x9072000ff2 [0x104])) (nd (lf 0xcb1000ff2 [0x1010006]) (lf 0x18f2100ff2 [0x10702010103,0x10501040108])))))))
def RtM7 : BST := (BN 358119171 18560 (BN 314339853 12800 (BN 287581791 3072 (BN 272029152 24961 (BN 262397779 384 (BN 233840560 29184 (BN 221940405 512 (BN 217656315 21120 (BL 203787088 30208) BE) (BL 232267423 15744)) (BN 256449362 15872 (BN 251957219 6784 (BL 241895268 25728) BE) (BL 259100686 29056))) (BN 267583103 2305 (BN 263974444 25089 (BN 263623681 30080 (BL 262487971 25472) BE) (BL 265168690 29952)) (BN 268464356 6273 (BN 268457672 28544 (BL 267900034 23168) BE) (BL 269962381 11648)))) (BN 277880784 16897 (BN 274197595 8192 (BN 272360331 33024 (BN 272240893 32512 (BL 272069387 6145) BE) (BL 273455526 27008)) (BN 276927919 7296 (BN 275852719 16384 (BL 274466831 24960) BE) (BL 276955911 10496))) (BN 282973655 23040 (BN 280693725 20224 (BN 280401690 25729 (BL 278467501 22144) BE) (BL 280701340 24704)) (BN 284779948 27776 (BN 284455192 31616 (BL 283213170 4224) BE) (BL 285398420 11776))))) (BN 302204407 8064 (BN 295904986 9856 (BN 292176914 17664 (BN 289766498 20992 (BN 287991007 20608 (BL 287649168 4480) BE) (BL 291692375 33152)) (BN 295008648 20096 (BN 293630954 24064 (BL 293524964 17152) BE) (BL 295603627 5633))) (BN 299208658 5505 (BN 297958864 32000 (BN 297547251 769 (BL 296618175 21760) BE) (BL 298648770 25088)) (BN 301448851 13952 (BN 301264321 6400 (BL 300367143 29696) BE) (BL 302081093 29312)))) (BN 308781844 3328 (BN 304981306 10881 (BN 304583629 29185 (BN 304075884 31488 (BL 302432839 8321) BE) (BL 304937258 20352)) (BN 307767545 22784 (BN 306034508 3840 (BL 305908473 14976) BE) (BL 308585712 16000))) (BN 310809837 19968 (BN 310465842 22912 (BN 310135801 25856 (BL 310107185 25473) BE) (BL 310651633 30464)) (BN 312234540 20736 (BN 312206434 16768 (BL 311206891 32384) BE) (BL 312488897 7936)))))) (BN 333862617 0 (BN 322510739 25601 (BN 318041029 14208 (BN 316744105 25984 (BN 315712030 11904 (BN 315571775 23680 (BL 314555878 3712) BE) (BL 315910303 21121)) (BN 317658329 23552 (BN 317260858 8576 (BL 317168111 19200) BE) (BL 317933355 6785))) (BN 320355214 32640 (BN 319209376 27648 (BN 318795312 5760 (BL 318197491 19328) BE) (BL 319246644 31232)) (BN 321538386 6528 (BN 321079233 21504 (BL 320376550 21248) BE) (BL 321729190 897)))) (BN 326543926 31360 (BN 324917763 13568 (BN 323598678 18048 (BN 323297608 9985 (BL 322875723 17536) BE) (BL 324871520 3584)) (BN 326200088 17537 (BN 325603529 31872 (BL 324983583 1280) BE) (BL 326537255 11264))) (BN 329794212 21888 (BN 328376515 21632 (BN 326951812 21376 (BL 326938802 8704) BE) (BL 328431499 9729)) (BN 332514023 29568 (BN 332394676 7169 (BL 332120577 10753) BE) (BL 332851796 9344))))) (BN 348052918 8448 (BN 340079345 257 (BN 335724372 29440 (BN 335439604 12288 (BN 335259257 5376 (BL 334482983 22016) BE) (BL 335708393 1920)) (BN 338864288 5248 (BN 338114334 29057 (BL 336628695 10624) BE) (BL 339397347 28032))) (BN 344182338 29953 (BN 340863758 7424 (BN 340531645 28800 (BL 340191581 17408) BE) (BL 341562999 24320)) (BN 347479547 10113 (BN 346464836 7680 (BL 345236031 16512) BE) (BL 347584417 27904)))) (BN 351157719 25857 (BN 349179158 26496 (BN 348971220 16128 (BN 348326810 26368 (BL 348161807 16896) BE) (BL 349059720 32896)) (BN 350074412 10368 (BN 349885035 30720 (BL 349277366 6016) BE) (BL 350970721 26880))) (BN 354519544 7168 (BN 353579198 30209 (BN 352882397 5888 (BL 351373528 19456) BE) (BL 354406930 2304)) (BN 356814684 17792 (BN 356576615 7681 (BL 354657468 640) BE) (BL 357965047 23296))))))) (BN 392084915 7808 (BN 375521979 17024 (BN 367915485 24832 (BN 362271190 18432 (BN 358728004 30081 (BN 358694747 27264 (BN 358593892 15745 (BL 358572596 29441) BE) (BL 358700434 13824)) (BN 360016803 11008 (BN 359612974 9472 (BL 358826105 32385) BE) (BL 361502033 26752))) (BN 365440957 1152 (BN 363293596 25600 (BN 362792075 23808 (BL 362362302 14080) BE) (BL 363374275 26624)) (BN 367382768 19584 (BN 367218616 129 (BL 366543854 22272) BE) (BL 367799869 32128)))) (BN 372627923 12928 (BN 369125026 4736 (BN 368710042 8320 (BN 368186723 4608 (BL 368016081 2048) BE) (BL 368906506 28160)) (BN 371704189 2177 (BN 370922825 30336 (BL 370706023 33153) BE) (BL 371776207 10752))) (BN 374188406 20993 (BN 373852794 24192 (BN 373850344 28288 (BL 373695457 22656) BE) (BL 374155711 19072)) (BN 374999842 30848 (BN 374388440 2176 (BL 374385336 13184) BE) (BL 375339658 29313))))) (BN 385071600 24448 (BN 380425692 4096 (BN 378412068 16640 (BN 377235029 2816 (BN 377185970 32256 (BL 376364365 17280) BE) (BL 377894614 896)) (BN 379100292 31744 (BN 378828103 11520 (BL 378765135 12032) BE) (BL 379153009 12544))) (BN 383130025 22528 (BN 381407662 30592 (BN 380964237 26112 (BL 380494203 14336) BE) (BL 382643668 18688)) (BN 383939190 18176 (BN 383736903 20480 (BL 383523003 32768) BE) (BL 384674282 6912)))) (BN 388497792 31489 (BN 386551423 19712 (BN 386295724 21249 (BN 385949322 768 (BL 385794316 10880) BE) (BL 386533073 27136)) (BN 387206322 9088 (BN 387026529 14720 (BL 386707246 13696) BE) (BL 387674379 17920))) (BN 390286612 12416 (BN 389548344 385 (BN 389290565 15616 (BL 388982522 23424) BE) (BL 390277299 3200)) (BN 391381087 29824 (BN 391315992 18816 (BL 391034185 20864) BE) (BL 391882652 2944)))))) (BN 424492029 18944 (BN 410450361 14592 (BN 402940610 14465 (BN 397780516 24576 (BN 395858175 14848 (BN 394777718 4352 (BL 393367791 26240) BE) (BL 396433686 5632)) (BN 400961841 11392 (BN 399719891 22400 (BL 398948164 10240) BE) (BL 402797260 9216))) (BN 408826894 1792 (BN 406874246 128 (BN 406864321 11136 (BL 403644971 10112) BE) (BL 407683178 31104)) (BN 410129806 13440 (BN 410010823 32129 (BL 409121247 26753) BE) (BL 410419968 12672)))) (BN 415823372 15232 (BN 412799180 27392 (BN 411699679 9984 (BN 411628890 16256 (BL 410451795 6272) BE) (BL 412742039 7552)) (BN 414798513 13312 (BN 413683196 25216 (BL 413247519 28672) BE) (BL 415255326 9728))) (BN 419727460 19840 (BN 417302038 14721 (BN 417115227 18304 (BL 415930233 5120) BE) (BL 418270197 2560)) (BN 421663634 15360 (BN 420892355 256 (BL 420796747 7040) BE) (BL 421934009 1664))))) (BN 450650418 6913 (BN 437614936 14464 (BN 432552585 9601 (BN 429583625 15488 (BN 427993724 3456 (BL 425539040 1536) BE) (BL 431778752 22529)) (BN 437035221 2688 (BN 436136270 15104 (BL 435236836 9600) BE) (BL 437093765 13056))) (BN 445137336 17153 (BN 444333904 8960 (BN 441174041 12160 (BL 439195121 3968) BE) (BL 444606373 28416)) (BN 449146239 2432 (BN 449098473 8832 (BL 445755871 30976) BE) (BL 450478075 14849)))) (BN 480032962 6144 (BN 462450167 28928 (BN 458450959 1024 (BN 457700646 1408 (BL 454255449 6656) BE) (BL 461684944 4992)) (BN 468286784 23936 (BN 466014853 5504 (BL 462929105 14977) BE) (BL 473031155 15105))) (BN 487167368 11009 (BN 484439225 25344 (BN 483555209 27520 (BL 483108438 1665) BE) (BL 484687631 4864)) (BN 494872269 14593 (BL 492591522 1153) (BL 552689605 1537))))))))
def RtT8 : BTree NodeData := nd (nd (nd (nd (lf 0x10007f1 [0x10701010006,0x10801030105]) (lf 0x32007f1 [0x10700030001,0x10401080105])) (lf 0x20007f1 [0x10501070001,0x10401080103])) (nd (lf 0x210007f1 [0x10701010006,0x10801030105]) (lf 0x21007f1 [0x10501070001,0x10401080103]))) (nd (nd (lf 0x110007f1 [0x10701010006,0x10801030105]) (lf 0x320007f1 [0x10700010006,0x10801030105])) (nd (lf 0x310007f1 [0x10701010006,0x10801030105]) (lf 0x321007f1 [0x10501070001,0x10401080103])))
def RtM8 : BST := (BN 372925265 11776 (BN 324840700 10880 (BN 293104894 12416 (BN 272240893 16128 (BN 263879920 4097 (BN 227299740 2304 (BN 223694709 2816 (BL 215940906 4608) BE) (BN 250045658 13952 (BL 241990950 14209) BE)) (BN 267583103 6657 (BN 266172889 15872 (BL 264304362 7040) BE) (BN 271604219 17792 (BL 268315918 4225) BE))) (BN 284455192 10752 (BN 275673506 12800 (BN 274227597 14208 (BL 272374642 11264) BE) (BN 280798636 15104 (BL 276315710 3329) BE)) (BN 288915934 12288 (BN 286341345 4352 (BL 284869138 2817) BE) (BL 289934713 4736)))) (BN 309343614 7296 (BN 302120905 15616 (BN 298622399 16640 (BN 295309698 0 (BL 295008648 17536) BE) (BN 301673165 8576 (BL 300497649 3457) BE)) (BN 304981306 1921 (BN 304156608 2560 (BL 302834720 9728) BE) (BN 306034508 10368 (BL 305550679 11520) BE))) (BN 312760150 11392 (BN 310793812 18688 (BN 310157138 17920 (BL 309499999 4737) BE) (BN 312631076 3840 (BL 312231153 3072) BE)) (BN 323008111 17152 (BN 321060055 4992 (BL 314463665 8704) BE) (BL 324709184 14720))))) (BN 354380871 11008 (BN 338268943 7168 (BN 333561567 17664 (BN 330157123 4096 (BN 327016659 9856 (BL 324871520 13312) BE) (BN 333073048 9600 (BL 332120577 1665) BE)) (BN 335439604 15360 (BN 334176240 768 (BL 333893028 3968) BE) (BN 336589102 16384 (BL 336413793 5633) BE))) (BN 345936187 11648 (BN 341562999 13568 (BN 341547684 6785 (BL 338988805 5376) BE) (BN 345034128 14337 (BL 341816761 3712) BE)) (BN 352909477 8960 (BN 349059720 14464 (BL 346420016 10496) BE) (BL 353088836 14080)))) (BN 363383552 15232 (BN 357182135 4353 (BN 354825809 16256 (BN 354450305 2305 (BL 354406930 6656) BE) (BN 356663073 3456 (BL 356411772 2944) BE)) (BN 360595732 5761 (BN 360016803 2432 (BL 358385354 3584) BE) (BN 363374275 18432 (BL 360818549 7553) BE))) (BN 371488144 4480 (BN 366791581 4864 (BN 365164580 13056 (BL 364717781 3328) BE) (BN 369378428 16896 (BL 369216067 16000) BE)) (BN 372131187 4609 (BN 371776207 1664 (BL 371704189 6401) BE) (BL 372729159 6144)))))) (BN 424815864 5632 (BN 397133915 8064 (BN 385794316 1920 (BN 377653925 8320 (BN 375272456 13824 (BN 374561748 5248 (BL 374388440 6400) BE) (BN 377270775 14336 (BL 375893902 12672) BE)) (BN 383308195 7424 (BN 381207315 16768 (BL 379153009 10112) BE) (BN 385000488 7681 (BL 384705821 15744) BE))) (BN 392928722 5504 (BN 388320866 4224 (BN 387612639 18048 (BL 387131934 8321) BE) (BN 391881989 17280 (BL 391381087 18176) BE)) (BN 395166275 897 (BN 394766379 11136 (BL 393991111 6272) BE) (BL 397107204 11904)))) (BN 415348808 14848 (BN 403660389 9344 (BN 398966504 8832 (BN 398352876 128 (BL 397741287 640) BE) (BN 401927194 18560 (BL 401914844 6016) BE)) (BN 412161715 9984 (BN 412102733 9472 (BL 405139055 9088) BE) (BN 414773948 10624 (BL 413581399 9216) BE))) (BN 418483437 5888 (BN 417586201 2945 (BN 416761156 5760 (BL 415511144 13440) BE) (BN 418395867 8192 (BL 418024520 15488) BE)) (BN 419538517 10240 (BN 419348214 1025 (BL 419174018 16512) BE) (BL 424103233 5120))))) (BN 454994909 12032 (BN 439699344 14592 (BN 431586227 6912 (BN 429934006 18304 (BN 428371511 6784 (BL 426319600 7936) BE) (BN 431481641 1408 (BL 430434908 17408) BE)) (BN 436873671 2688 (BN 433314230 512 (BL 432202623 13696) BE) (BN 438426316 12160 (BL 437698369 2049) BE))) (BN 448353021 6528 (BN 444948216 3200 (BN 442888193 7808 (BL 441165912 7680) BE) (BN 447160472 5249 (BL 445668770 6529) BE)) (BN 452743593 1536 (BN 451963344 17024 (BL 449220620 7552) BE) (BL 454302141 11905)))) (BN 466893303 384 (BN 460667326 1280 (BN 455990983 8448 (BN 455804204 13184 (BL 455780807 9857) BE) (BN 458450959 256 (BL 456973356 14976) BE)) (BN 463835515 9729 (BN 462415831 12928 (BL 462356849 11777) BE) (BL 464837640 1793))) (BN 487167368 2433 (BN 475513638 1024 (BN 475229600 9345 (BL 468097699 12544) BE) (BN 483568346 896 (BL 477235919 1152) BE)) (BN 505912954 513 (BN 504493270 1792 (BL 490338709 2176) BE) (BL 518511379 2048)))))))
def RtT9 : BTree NodeData := lf 0x3f0 [0x500070001,0x400080003]
def RtM9 : BST := (BN 342796575 896 (BN 298764578 1024 (BN 274078157 128 (BL 262449212 769) (BL 286631151 897)) (BN 334176240 256 (BL 300597167 512) BE)) (BN 371717225 641 (BN 358580996 384 (BL 350851283 768) (BL 370687712 640)) (BN 392928722 0 (BL 373195891 513) BE)))
def RtL : Nat → Option (BTree NodeData) | 4 => some RtT4 | 5 => some RtT5 | 6 => some RtT6 | 7 => some RtT7 | 8 => some RtT8 | 9 => some RtT9 | _ => none
def RtM : Nat → BST | 5 => RtM5 | 6 => RtM6 | 7 => RtM7 | 8 => RtM8 | 9 => RtM9 | _ => BE
end CertData
noncomputable section CertVerify
abbrev ok (f : Forest) (k : Nat) (t : BTree NodeData) := t.all (fastNodeOK f k) = true
def base0 (_ : Nat) : List Sig × Sig × Nat := ([], 0, 0)
private theorem base0_s : ∀ k, k ≠ 0 → LowerBV (base0 k).1 (base0 k).2.1 (base0 k).2.2 := fun _ _ _ _ _ _ => Nat.zero_le _
def fM3 : Forest := ⟨7,tM3,3,M3P,M3N,M3R,M3A,M3C,M3L,M3M⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem M3v : graphValid fM3 base0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem M3k3 : ok fM3 3 M3T3 := by decide +kernel
private theorem M3lv : levelsChecked fM3 := by
  intro k hk tree ht; change k ≤ 3 at hk; interval_cases k
  all_goals simp [fM3,M3L] at ht
  · subst ht; exact M3k3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowM3 : LowerBV (rawOf 7) tM3 4 :=
  lower_forest fM3 base0 base0_s M3v M3lv (by decide +kernel)
def base1 : Nat → List Sig × Sig × Nat | 1 => (rawOf 7,tM3,4) | _ => ([],0,0)
private theorem base1_s : ∀ k, k ≠ 0 → LowerBV (base1 k).1 (base1 k).2.1 (base1 k).2.2 := by
  intro k _; match k with
  | 1 => exact lowM3
  | 0 | _ + 2 => exact fun _ _ _ _ => Nat.zero_le _
def fM4 : Forest := ⟨15,tM4,6,M4P,M4N,M4R,M4A,M4C,M4L,M4M⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem M4v : graphValid fM4 base1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem M4k3 : ok fM4 3 M4T3 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem M4k4 : ok fM4 4 M4T4 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem M4k5 : ok fM4 5 M4T5 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem M4k6 : ok fM4 6 M4T6 := by decide +kernel
private theorem M4lv : levelsChecked fM4 := by
  intro k hk tree ht; change k ≤ 6 at hk; interval_cases k
  all_goals simp [fM4,M4L] at ht
  · subst ht; exact M4k3
  · subst ht; exact M4k4
  · subst ht; exact M4k5
  · subst ht; exact M4k6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowM4 : LowerBV (rawOf 15) tM4 7 :=
  lower_forest fM4 base1 base1_s M4v M4lv (by decide +kernel)
def base2 : Nat → List Sig × Sig × Nat | 1 => (rawOf 7,tM3,4) | 2 => (rawOf 15,tM4,7) | _ => ([],0,0)
private theorem base2_s : ∀ k, k ≠ 0 → LowerBV (base2 k).1 (base2 k).2.1 (base2 k).2.2 := by
  intro k _; match k with
  | 1 => exact lowM3
  | 2 => exact lowM4
  | 0 | _ + 3 => exact fun _ _ _ _ => Nat.zero_le _
def fF1 : Forest := ⟨31,tF1,6,F1P,F1N,F1R,F1A,F1C,F1L,F1M⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem F1v : graphValid fF1 base2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F1k3 : ok fF1 3 F1T3 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F1k4 : ok fF1 4 F1T4 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F1k5 : ok fF1 5 F1T5 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F1k6 : ok fF1 6 F1T6 := by decide +kernel
private theorem F1lv : levelsChecked fF1 := by
  intro k hk tree ht; change k ≤ 6 at hk; interval_cases k
  all_goals simp [fF1,F1L] at ht
  · subst ht; exact F1k3
  · subst ht; exact F1k4
  · subst ht; exact F1k5
  · subst ht; exact F1k6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowF1 : LowerBV (rawOf 31) tF1 7 :=
  lower_forest fF1 base2 base2_s F1v F1lv (by decide +kernel)
def base3 : Nat → List Sig × Sig × Nat | 1 => (rawOf 7,tM3,4) | 2 => (rawOf 15,tM4,7) | 3 => (rawOf 31,tF1,7) | _ => ([],0,0)
private theorem base3_s : ∀ k, k ≠ 0 → LowerBV (base3 k).1 (base3 k).2.1 (base3 k).2.2 := by
  intro k _; match k with
  | 1 => exact lowM3
  | 2 => exact lowM4
  | 3 => exact lowF1
  | 0 | _ + 4 => exact fun _ _ _ _ => Nat.zero_le _
def fF2 : Forest := ⟨31,tF2,6,F2P,F2N,F2R,F2A,F2C,F2L,F2M⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem F2v : graphValid fF2 base3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F2k2 : ok fF2 2 F2T2 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F2k3 : ok fF2 3 F2T3 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F2k4 : ok fF2 4 F2T4 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F2k5 : ok fF2 5 F2T5 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F2k6 : ok fF2 6 F2T6 := by decide +kernel
private theorem F2lv : levelsChecked fF2 := by
  intro k hk tree ht; change k ≤ 6 at hk; interval_cases k
  all_goals simp [fF2,F2L] at ht
  · subst ht; exact F2k2
  · subst ht; exact F2k3
  · subst ht; exact F2k4
  · subst ht; exact F2k5
  · subst ht; exact F2k6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowF2 : LowerBV (rawOf 31) tF2 7 :=
  lower_forest fF2 base3 base3_s F2v F2lv (by decide +kernel)
def base4 : Nat → List Sig × Sig × Nat | 1 => (rawOf 7,tM3,4) | 2 => (rawOf 15,tM4,7) | 3 => (rawOf 31,tF1,7) | 4 => (rawOf 31,tF2,7) | _ => ([],0,0)
private theorem base4_s : ∀ k, k ≠ 0 → LowerBV (base4 k).1 (base4 k).2.1 (base4 k).2.2 := by
  intro k _; match k with
  | 1 => exact lowM3
  | 2 => exact lowM4
  | 3 => exact lowF1
  | 4 => exact lowF2
  | 0 | _ + 5 => exact fun _ _ _ _ => Nat.zero_le _
def fF3 : Forest := ⟨31,tF3,6,F3P,F3N,F3R,F3A,F3C,F3L,F3M⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem F3v : graphValid fF3 base4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F3k3 : ok fF3 3 F3T3 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F3k4 : ok fF3 4 F3T4 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F3k5 : ok fF3 5 F3T5 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F3k6 : ok fF3 6 F3T6 := by decide +kernel
private theorem F3lv : levelsChecked fF3 := by
  intro k hk tree ht; change k ≤ 6 at hk; interval_cases k
  all_goals simp [fF3,F3L] at ht
  · subst ht; exact F3k3
  · subst ht; exact F3k4
  · subst ht; exact F3k5
  · subst ht; exact F3k6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowF3 : LowerBV (rawOf 31) tF3 7 :=
  lower_forest fF3 base4 base4_s F3v F3lv (by decide +kernel)
def base5 : Nat → List Sig × Sig × Nat | 1 => (rawOf 7,tM3,4) | 2 => (rawOf 15,tM4,7) | 3 => (rawOf 31,tF1,7) | 4 => (rawOf 31,tF2,7) | 5 => (rawOf 31,tF3,7) | _ => ([],0,0)
private theorem base5_s : ∀ k, k ≠ 0 → LowerBV (base5 k).1 (base5 k).2.1 (base5 k).2.2 := by
  intro k _; match k with
  | 1 => exact lowM3
  | 2 => exact lowM4
  | 3 => exact lowF1
  | 4 => exact lowF2
  | 5 => exact lowF3
  | 0 | _ + 6 => exact fun _ _ _ _ => Nat.zero_le _
def fF4 : Forest := ⟨31,tF4,5,F4P,F4N,F4R,F4A,F4C,F4L,F4M⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem F4v : graphValid fF4 base5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem F4k5 : ok fF4 5 F4T5 := by decide +kernel
private theorem F4lv : levelsChecked fF4 := by
  intro k hk tree ht; change k ≤ 5 at hk; interval_cases k
  all_goals simp [fF4,F4L] at ht
  · subst ht; exact F4k5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowF4 : LowerBV (rawOf 31) tF4 6 :=
  lower_forest fF4 base5 base5_s F4v F4lv (by decide +kernel)
def base6 : Nat → List Sig × Sig × Nat | 1 => (rawOf 7,tM3,4) | 2 => (rawOf 15,tM4,7) | 3 => (rawOf 31,tF1,7) | 4 => (rawOf 31,tF2,7) | 5 => (rawOf 31,tF3,7) | 6 => (rawOf 31,tF4,6) | _ => ([],0,0)
private theorem base6_s : ∀ k, k ≠ 0 → LowerBV (base6 k).1 (base6 k).2.1 (base6 k).2.2 := by
  intro k _; match k with
  | 1 => exact lowM3
  | 2 => exact lowM4
  | 3 => exact lowF1
  | 4 => exact lowF2
  | 5 => exact lowF3
  | 6 => exact lowF4
  | 0 | _ + 7 => exact fun _ _ _ _ => Nat.zero_le _
def fRt : Forest := ⟨63,tRt,9,RtP,RtN,RtR,RtA,RtC,RtL,RtM⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem Rtv : graphValid fRt base6 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem Rtk4 : ok fRt 4 RtT4 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem Rtk5 : ok fRt 5 RtT5 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem Rtk6 : ok fRt 6 RtT6 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem Rtk7 : ok fRt 7 RtT7 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem Rtk8 : ok fRt 8 RtT8 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem Rtk9 : ok fRt 9 RtT9 := by decide +kernel
private theorem Rtlv : levelsChecked fRt := by
  intro k hk tree ht; change k ≤ 9 at hk; interval_cases k
  all_goals simp [fRt,RtL] at ht
  · subst ht; exact Rtk4
  · subst ht; exact Rtk5
  · subst ht; exact Rtk6
  · subst ht; exact Rtk7
  · subst ht; exact Rtk8
  · subst ht; exact Rtk9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowRt : LowerBV (rawOf 63) tRt 10 :=
  lower_forest fRt base6 base6_s Rtv Rtlv (by decide +kernel)
end CertVerify

def targetFun (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4007717568 * 2 ^ 32 + 3969951872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def smallCircuit : Circuit :=
  ⟨[⟨.or, [5, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 15]⟩], 16⟩

private theorem witnessMonotone : Monotone2 smallCircuit := by
  intro g hg
  simp only [smallCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩

def idx6 (x : Fin 6 → Bool) : Nat :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
  (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0)
private theorem sum_fin6 (x : Fin 6 → Bool) :
    (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = idx6 x := by
  simp [Fin.sum_univ_six, idx6]
private theorem witnessCorrectFast : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    smallCircuit.eval [b0, b1, b2, b3, b4, b5] =
    Nat.testBit (4007717568 * 2 ^ 32 + 3969951872)
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) := by
  decide +kernel
private theorem witnessCorrect (x : Fin 6 → Bool) : smallCircuit.eval (List.ofFn x) = targetFun x := by
  rw [targetFun, sum_fin6, idx6, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact witnessCorrectFast (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

def sample6 (r : Row) (i : Fin 6) : Bool := bitBV r ((rawOf 63).getD i.val zeroBV)
private theorem raw63_list : List.ofFn (fun i : Fin 6 => (rawOf 63).getD i.val zeroBV) = rawOf 63 := rfl
private theorem sample6_eq (r : Row) :
    List.ofFn (sample6 r) = ((rawOf 63).map observeBV).map (fun f => f r) := by
  rw [← raw63_list, List.map_map, List.map_ofFn]; rfl
private theorem sample6_targetFast : ∀ r : Row, Nat.testBit (4007717568 * 2 ^ 32 + 3969951872) (idx6 (sample6 r)) = bitBV r tRt := by decide +kernel
private theorem sample6_target (r : Row) : targetFun (sample6 r) = bitBV r tRt := by
  rw [targetFun, sum_fin6]; exact sample6_targetFast r

private theorem fanInTwo_ops {C : Circuit} (h : FanInTwo C) :
    ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
  intro g hg; obtain ⟨ho, hl⟩ := h g hg; refine ⟨?_, hl⟩
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ho

private theorem mainProof (s : ℕ) (h : HasCircuitSize 6 targetFun s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = targetFun x := by
  classical
  obtain ⟨C, hFanIn, hSize, hEval⟩ := h
  by_cases big : 11 ≤ C.size
  · have hsc : smallCircuit.size = 11 := rfl
    exact ⟨smallCircuit, witnessMonotone, by omega, witnessCorrect⟩
  have hfit := fanInTwo_ops hFanIn
  by_cases mono : ∀ g ∈ C.gates, g.op ≠ GateOp.not
  · refine ⟨C, ?_, hSize, hEval⟩
    intro g hg; obtain ⟨ops, ar⟩ := hfit g hg; refine ⟨?_, ar⟩
    rcases ops with a | b | c
    · exact Or.inl a
    · exact Or.inr b
    · exact (mono g hg c).elim
  push Not at mono
  obtain ⟨g, hg, hop⟩ := mono
  have hlt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h1 | h1
    · exact h1
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h1) g hg
      simp [isNot, hop] at eq
  obtain ⟨q, bank, hq, hreach, hsup⟩ := circuit_reach ((rawOf 63).map observeBV) C.gates ((rawOf 63).map observeBV)
    0 ((rawOf 63).map observeBV) hfit Reach.start (fun a ha => Or.inl ha)
  have hout : (execWires C.gates ((rawOf 63).map observeBV)).getD C.output (fun _ => false) = observeBV tRt := by
    funext r
    have hev := execWires_at C.gates ((rawOf 63).map observeBV) r
    have hr1 : ((execWires C.gates ((rawOf 63).map observeBV)).getD C.output (fun _ => false)) r =
        ((execWires C.gates ((rawOf 63).map observeBV)).map (fun f => f r)).getD C.output false := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (execWires C.gates ((rawOf 63).map observeBV))[C.output]? <;> rfl
    rw [hr1, hev, ← sample6_eq r]
    exact (hEval (sample6 r)).trans (sample6_target r)
  have havail : Available bank (observeBV tRt) := hout ▸ avail_getD hsup C.output
  have hlb := lowRt q bank hreach havail
  simp [Circuit.size] at big
  omega

end PEqualNP.Outside.L_meta_123280

open PEqualNP.Outside.L_meta_123280 in
theorem PEqualNP.Outside.L_meta_123280 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3969951872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969951872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) :=
  mainProof
