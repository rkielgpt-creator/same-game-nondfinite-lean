module

public import SameGame.Commands

@[expose] public section

/-!
# The rank-one decomposition of Section 4.1

The path is in the first copy, with all three initial residues equal to one.
The two permuted subpaths each consist of one silent edge. In the annotated
tape its negative state token records the edge and is called `quiet`.
-/

namespace SameGame.RankOne
open Graph Commands

variable (q : Axes)

def x := residue q.ha (0+1)
def y := residue q.hb (0+1)
def z := residue q.hc (0+1)

def L := State.L q (x q) (y q)
def P := State.P q (x q) (y q)
def H := State.H q (x q) (z q)
def T := State.T q (y q) (z q)
def R := State.R q (y q) (z q)

theorem openF : Open (P q) (.F q) (zeroL q.left) := by
  simpa only [P, x, y, zeroL, Axes.left, down_residue] using Open.F q (x q) (y q)

theorem closeF : Close (zeroR q.left) (.F q) (H q) := by
  simpa only [H, x, z, zeroR, Axes.left, down_residue] using Close.F q (x q) (z q)

theorem openG : Open (H q) (.G q) (zeroL q.right) := by
  simpa only [H, x, z, zeroL, Axes.right, down_residue] using Open.G q (x q) (z q)

theorem closeG : Close (zeroR q.right) (.G q) (T q) := by
  simpa only [T, y, z, zeroR, Axes.right, down_residue] using Close.G q (y q) (z q)

/-- An ordinary state seam. -/
def S (s : State) : List (Token q) := [.endS (false,s), .beginS (false,s)]

/-- The two consecutive seams at the ends of a silent edge. -/
def inner (p : Axes) : List (Token q) :=
  S q (zeroL p) ++ [.quiet false p, .beginS (false,zeroR p)]

theorem two (p : Axes) :
    Chain (.post (false,zeroL p)) (inner q p) (.pre (false,zeroR p)) 2 :=
  .cons (.seam _) (.cons (.silent false p) (.nil _))

private theorem frame {s u v t : State} {l : Label}
    (o : Open s l u) (c : Close v l t) {xs : List (Token q)} {k : Nat}
    (h : Chain (.post (false,u)) xs (.pre (false,v)) k) :
    Valid (.pre (false,s)) (.push false o :: (xs ++ [.pop false c])) (.post (false,t)) := by
  refine .par false o c xs (.cons (.push false o) (h.tape.join (Tape.one (.pop false c)))) ?_
  rw [edges_cons, edges_append]
  exact .wrap o h.path c

def F : List (Token q) :=
  .push false (openF q) :: (inner q q.left ++ [.pop false (closeF q)])

def G : List (Token q) :=
  .push false (openG q) :: (inner q q.right ++ [.pop false (closeG q)])

theorem validF : Valid (.pre (false,P q)) (F q) (.post (false,H q)) :=
  frame q (openF q) (closeF q) (two q q.left)

theorem validG : Valid (.pre (false,H q)) (G q) (.post (false,T q)) :=
  frame q (openG q) (closeG q) (two q q.right)

/-- Strictly between the two A tokens the five intervals are
the P seam, the F bracket, the H seam, the G bracket and the T seam. -/
def interior : List (Token q) :=
  S q (P q) ++ (F q ++ (S q (H q) ++ (G q ++ S q (T q))))

theorem five : Chain (.post (false,P q)) (interior q) (.pre (false,T q)) 5 :=
  .cons (.seam _) (.cons (validF q) (.cons (.seam _) (.cons (validG q)
    (.cons (.seam _) (.nil _)))))

def outer : List (Token q) :=
  .push false (.A q (x q) (y q)) :: (interior q ++ [.pop false (.A q (y q) (z q))])

theorem validA : Valid (.pre (false,L q)) (outer q) (.post (false,R q)) :=
  frame q (.A q (x q) (y q)) (.A q (y q) (z q)) (five q)

/-- Include the two state tokens outside the A interval. -/
def commands : List (Token q) :=
  .beginS (false,L q) :: (outer q ++ [.endS (false,R q)])

theorem example_at_rank_one (hq : 1 < q.period) :
    Rank q (x q) (y q) (z q) 1 ∧
    Chain (.post (false,P q)) (interior q) (.pre (false,T q)) 5 ∧
    Valid (.pre (false,L q)) (outer q) (.post (false,R q)) ∧
    Tape .outside (commands q) .outside ∧
    Path q false (false,L q) (edges (commands q)) (false,R q) ∧
    (edges (commands q)).length = 8 :=
  ⟨⟨hq,rfl,rfl,rfl⟩, five q, validA q,
    .cons (.beginS (false,L q)) ((validA q).tape.join (Tape.one (.endS (false,R q)))),
    (validA q).path, rfl⟩

end SameGame.RankOne
