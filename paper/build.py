#!/usr/bin/env python3
"""Join the three PDFs while preserving each paper's own local links.

Rebuild overview.tex and each part's main.tex first if their content changed.
Optional publishing dependency: pypdf 6.21.4 (not needed for verification).
"""
from pathlib import Path
from pypdf import PdfReader, PdfWriter
from pypdf.generic import NameObject, ArrayObject

here=Path(__file__).resolve().parent
book=PdfWriter()
book.add_metadata({"/Title":"Covering by double disks: approximation and parameterized complexity",
                   "/Author":"Yuanhongde Wang", "/Subject":"Dagstuhl Seminar 25201, section 5.1"})
for title,source in [("Overview",here/"overview.pdf"),
                     ("I. Approximation",here.parent/"q1/paper/main.pdf"),
                     ("II. Optimal support",here.parent/"q2/paper/main.pdf")]:
    reader=PdfReader(source)
    start=len(book.pages)
    for page in reader.pages:
        book.add_page(page)
    parent=book.add_outline_item(title,start)
    for node in reader.outline:
        if isinstance(node,list):
            continue
        n=reader.get_destination_page_number(node)
        if n is not None:
            book.add_outline_item(node.title,start+n,parent=parent)
    for n in range(len(reader.pages)):
        for ann in book.pages[start+n].get("/Annots",[]):
            a=ann.get_object().get("/A")
            if not a or a.get("/S")!="/GoTo":
                continue
            # Both papers have named destinations such as cite.report;
            # use page references instead of sharing a global namespace.
            target=reader.named_destinations[a["/D"]]
            page=start+reader.get_destination_page_number(target)
            a[NameObject("/D")]=ArrayObject([book.pages[page].indirect_reference,*target.dest_array[1:]])
with (here/"main.pdf").open("wb") as out:
    book.write(out)
print("Joined",len(book.pages),"pages")
