# Where dfi5's lemmas live after split_dfi5.py (one heavy def per file: the
# whole dfi5 overflowed the checker's machine stack). requal(text) turns a
# generated file's Q5.X( references into the right alias and adds the imports.
import re
FILES = {"r": ("dfi5r", ["NR"]), "w": ("dfi5w", ["NW"]), "s": ("dfi5s", ["HS1"]),
         "c": ("dfi5c", ["HC1"]), "p": ("dfi5p", ["PBM", "PBQ"])}
WHERE = {n: k for k, (_, ns) in FILES.items() for n in ns}
def requal(text):
    used = []
    for n, k in WHERE.items():
        text, c = re.subn(r"(?<![\w.])Q5\." + re.escape(n) + r"\(", "Q5" + k + "." + n + "(", text)
        if (c or ("Q5" + k + "." + n + "(") in text) and k not in used: used.append(k)
    imp = "import ./dfi5.bend as Q5\n"
    if imp in text:
        add = "".join(f"import ./{FILES[k][0]}.bend as Q5{k}\n" for k in FILES if k in used
                      and f"import ./{FILES[k][0]}.bend as Q5{k}\n" not in text)
        text = text.replace(imp, imp + add, 1)
    return text
