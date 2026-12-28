"""Compare fatou.py and kneser.py with Sheldon Levenstein's PARI programs.

PARI: output of the original programs (fatou.gp, attachment 1400, and
kneser.gp, attachment 1025 of tetrationforum.org) under PARI/GP 2.15.4.
PUBLISHED: sexp(-1/2) for base e after each pass of kneser.gp, as posted by
Sheldon at https://tetrationforum.org/showthread.php?tid=486&pid=6120#pid6120 .

Run time about one minute.
"""
import sys

from fatou import Fatou
from kneser import Kneser

# base: sexp(-1/2), sexp(1/2), slog(3), sexp(1/4+3i/2)
PARI_KNESER = {
    "1.5": ("0.61052162469981215104118739963353633560",
            "1.28087727794027296901334969942973068453",
            "6.45586852928284556986171624040571189252",
            ("1.42208672060674403817703802531812429993",
             "0.68900273734486318768473834677527612781")),
    "10": ("0.39392698954987672255589890690042259642",
           "2.47700560634496477508778170585465604319",
           "0.58833797290975819996686005011088088501",
           ("-0.05321207168988588621658636578161780551",
            "0.95279618159296264049929114221173161151")),
    "e": ("0.49856328794111443467961909249313329400",
          "1.64635423375119458097192403159211451820",
          "1.08824913613428800067400842869218046083",
          ("0.70187035963088904304105165481908786157",
           "1.24197480486526502766723386639824350278")),
}
# base: digits, terms and sexp(-1/2) of sexpinit; terms and radii of matrix_ir
PARI_FATOU = {
    "e": (35.47433838682182496, 16, 244, 112, "7/12", "24/25",
          "0.49856328794111443467961909249313"),
    "2": (33.59699731925548942, 24, 232, 112, "7/12", "24/25",
          "0.54476412145955673398012188582572"),
}
# matrix_ir(exp(1),32,8,8/10,7/10): ct_1, ct_2, sexp(-1/2) (truncation error 1e-12)
PARI_MATRIX_32 = ("-0.028344784775017652960267869974426",
                  "0.0015002274019217994496678261802602",
                  "0.49856328793930247767615659357763")
PUBLISHED = [
    "0.49855114028767537891166401244655", "0.49856330616566898032298548529033",
    "0.49856328805247482985620720695870", "0.49856328794127685577078081234199",
    "0.49856328794111357966546850464454", "0.49856328794111443478679527238125",
    "0.49856328794111443467429889486618", "0.49856328794111443467961715088127",
    "0.49856328794111443467961906029415", "0.49856328794111443467961909246830",
    "0.49856328794111443467961909249278", "0.49856328794111443467961909249313",
]
failed = 0


def check(name, ctx, value, expected, tol):
    global failed
    if isinstance(expected, tuple):
        expected = ctx.mpc(*expected)
    err = abs(value - ctx.convert(expected))
    ok = err <= tol
    failed += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}: difference {float(err):.1e}")


def values(solver):
    ctx = solver.ctx
    half = ctx.mpf(1) / 2
    return (solver.sexp(-half), solver.sexp(half), solver.slog(3),
            solver.sexp(ctx.mpc(half / 2, 3 * half)))


NAMES = ("sexp(-1/2)", "sexp(1/2)", "slog(3)", "sexp(1/4+3i/2)")

for base, expected in PARI_KNESER.items():
    K = Kneser(base)
    passes = []
    K._report = lambda bits: passes.append(K.sexp(-0.5))
    K.iterate()
    if base == "e":
        for n, (v, w) in enumerate(zip(passes, PUBLISHED), 1):
            check(f"kneser base e, published value after pass {n}", K.ctx, v, w, 1e-31)
    solvers = [("kneser", K, 1e-33)]
    for name in ("iterate", "matrix"):
        F = Fatou(base)
        getattr(F, name)()
        solvers.append((f"fatou {name}", F, 1e-31))
    for label, S, tol in solvers:
        for q, v, w in zip(NAMES, values(S), expected):
            check(f"{label} base {base}, {q}", S.ctx, v, w, tol)

for base, (digits, loops, terms, mterms, ctr, ir, half) in PARI_FATOU.items():
    F = Fatou(base)
    d, n, t = F.iterate()
    check(f"fatou iterate base {base}, digits reported", F.ctx, F.ctx.mpf(d), digits, 0.05)
    check(f"fatou iterate base {base}, passes", F.ctx, F.ctx.mpf(n), loops, 0)
    check(f"fatou iterate base {base}, terms", F.ctx, F.ctx.mpf(t), terms, 0)
    check(f"fatou iterate base {base}, sexp(-1/2)", F.ctx, F.sexp(-0.5), half, 1e-31)
    _, t, _ = F.matrix()
    check(f"fatou matrix base {base}, terms", F.ctx, F.ctx.mpf(t), mterms, 0)
    same = (str(F.ctr), str(F.ir)) == (ctr, ir)
    failed += not same
    print(f"{'ok  ' if same else 'FAIL'} fatou matrix base {base}, radii {F.ctr}, {F.ir}")

F = Fatou("e")
F.matrix(32, 8, "0.8", "0.7")
for q, v, w in zip(("ct_1", "ct_2", "sexp(-1/2)"), (F.ct[1], F.ct[2], F.sexp(-0.5)), PARI_MATRIX_32):
    check(f"fatou matrix(32,8,8/10,7/10) base e, {q}", F.ctx, v, w, 1e-31)

print("all checks passed" if not failed else f"{failed} checks failed")
sys.exit(bool(failed))
