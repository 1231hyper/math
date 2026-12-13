"""Compile the TeX twice, add vector running matter, retain internal links.

    python render_notes.py transcendental_dilates_zh
    python render_notes.py lech_lattice_zh
    python render_notes.py diagonal_simplices_zh
Dependencies: pdflatex, xelatex, reportlab, pypdf.  All files are local.
"""
import argparse
import io
from pathlib import Path
import subprocess
import reportlab
import re
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pypdf import PdfReader, PdfWriter
from reportlab.lib import colors
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parent
TITLE = {"transcendental_dilates": "Sums of dilates and conditional entropy",
         "transcendental_dilates_zh": "伸缩和集与条件熵",
         "lech_lattice": "Colengths of products and Lech's inequality",
         "lech_lattice_zh": "理想乘积的余长度与 Lech 不等式",
         "diagonal_simplices": "Lattice points in simplices and Fano superrigidity",
         "diagonal_simplices_zh": "单纯形格点与 Fano 簇的双有理超刚性"}
NAVY = colors.HexColor("#152F46")
TEAL = colors.HexColor("#076864")
PALE = colors.HexColor("#B9CFD0")


def source_directory(stem):
    return ROOT / stem.removesuffix("_zh").replace("_", "-")


def compile_body(stem, tmp_dir):
    for _ in range(2):
        run = subprocess.run(
            ["xelatex" if stem.endswith("_zh") else "pdflatex", "-no-shell-escape", "-file-line-error",
             "-interaction=nonstopmode", "-halt-on-error",
             "-output-directory=" + str(tmp_dir), "-jobname=" + stem,
             r"\def\VectorHeaders{1}\input{" + stem + ".tex}"],
            cwd=source_directory(stem), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout.decode(errors="replace")[-2000:])
    problems = [line for line in (tmp_dir / (stem + ".log")).read_text(
        errors="replace").splitlines() if any(phrase in line for phrase in
        ["Overfull", "undefined references", "multiply defined", "LaTeX Warning:", "Missing character:"])]
    if problems:
        raise RuntimeError(problems)


def build(stem, already_compiled=False):
    tmp_dir = ROOT / "tmp" / "pdfs"
    output = ROOT / "output" / "pdf"
    for directory in [tmp_dir, output]:
        directory.mkdir(parents=True, exist_ok=True)
    if not already_compiled:
        compile_body(stem, tmp_dir)
    script = PdfReader(tmp_dir / (stem + ".pdf"))
    count = len(script.pages)
    width, height = map(float, script.pages[0].mediabox[2:])
    outer, right = 26 * 72 / 25.4, width - 26 * 72 / 25.4
    layer = io.BytesIO()
    fonts = Path(reportlab.__file__).parent / "fonts"
    for name, file in [("Vera", "Vera.ttf"), ("VeraBold", "VeraBd.ttf")]:
        pdfmetrics.registerFont(TTFont(name, str(fonts / file)))
    doc = canvas.Canvas(layer, pagesize=(width, height), invariant=1,
                        initialFontName="Vera", initialFontSize=8.0)
    doc.setTitle(TITLE[stem])
    second = stem.startswith("lech_lattice")
    heading = "Colengths and Lech's inequality" if second else TITLE["transcendental_dilates"]
    if stem.endswith("_zh"):
        heading = ("Lech's inequality" if second else "Sums of dilates") + "   /   Chinese edition"
    topic = "COMMUTATIVE ALGEBRA" if second else "ADDITIVE COMBINATORICS"
    if stem.startswith("diagonal_simplices"):
        heading = "Lattice points and superrigidity" if not stem.endswith("_zh") else "Simplices and Fano manifolds   /   Chinese edition"
        topic = "ALGEBRAIC GEOMETRY"
    for index in range(1, count + 1):
        doc.setLineWidth(.5)
        doc.setStrokeColor(PALE)
        doc.line(outer, 55, right, 55)
        doc.setFillColor(TEAL)
        doc.setFont("VeraBold", 8.2)
        doc.drawString(outer, 39, "RESEARCH DRAFT")
        doc.setFont("Vera", 8.2)
        doc.setFillColor(NAVY)
        doc.drawString(outer + 94, 39, "13 December 2026")
        doc.setFont("VeraBold", 8.7)
        doc.drawRightString(right, 39, f"{index:02d}   /   {count:02d}")
        if index > 1:
            doc.line(outer, height - 55, right, height - 55)
            doc.setFont("Vera", 8.6)
            doc.drawString(outer, height - 44, heading)
            doc.setFont("VeraBold", 7.9)
            doc.setFillColor(TEAL)
            doc.drawRightString(right, height - 44, topic)
        doc.showPage()
    doc.save()
    layer.seek(0)
    overlay = PdfReader(layer)
    writer = PdfWriter()
    writer.clone_document_from_reader(script)
    for page, headings in zip(writer.pages, overlay.pages):
        page.merge_page(headings)
    writer.add_metadata({"/Title": TITLE[stem], "/Author": "",
                         "/Subject": "Internal research draft, prepared with AI assistance"})
    target = output / (stem + ".pdf")
    with target.open("wb") as stream:
        writer.write(stream)
    saved = PdfReader(target)
    assert len(saved.pages) == count
    links = sum(len(page["/Annots"]) for page in saved.pages if "/Annots" in page)
    assert links == sum(len(page["/Annots"]) for page in script.pages if "/Annots" in page)
    assert len(saved.named_destinations) == len(script.named_destinations)
    urls = set()
    for page in saved.pages:
        for entry in page.get("/Annots", []):
            annot = entry.get_object()
            action = annot.get("/A")
            dest = annot.get("/Dest")
            if action:
                action = action.get_object()
                if action.get("/S") == "/URI":
                    urls.add(str(action["/URI"]))
                if action.get("/S") == "/GoTo":
                    dest = action.get("/D")
            if isinstance(dest, str):
                assert dest in saved.named_destinations, dest
    tex = (source_directory(stem) / (stem + ".tex")).read_text(encoding="utf-8")
    expected = set(re.findall(r"\\href\{(https?://[^}]+)\}", tex))
    assert urls == expected and urls, (urls - expected, expected - urls)
    for target_page in saved.named_destinations.values():
        assert 0 <= saved.get_destination_page_number(target_page) < count
    print(stem, "pages", count, "links", links, "destinations", len(saved.named_destinations))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("name", choices=[stem for stem in TITLE if stem.endswith("_zh")])
    parser.add_argument("--compiled", action="store_true")
    args = parser.parse_args()
    build(args.name, args.compiled)
