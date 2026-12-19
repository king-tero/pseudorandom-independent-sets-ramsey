"""Combine the two pdfLaTeX outputs, retaining both sets of links and bookmarks."""
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from pypdf.generic import NameObject


def combine():
    root = Path(__file__).resolve().parent
    writer = PdfWriter()
    for filename, title, prefix in (
        ("ramsey.pdf", "Article", None),
        ("supplement.pdf", "Formal supplement", "S"),
    ):
        reader = PdfReader(root / filename)
        start = len(writer.pages)
        if not start:
            keys = ("/Title", "/Keywords", "/Author", "/CreationDate", "/ModDate")
            metadata = {key: reader.metadata[key] for key in keys}
            metadata["/Subject"] = "Research article with a guide to the Lean proofs"
            writer.add_metadata(metadata)

        # Both documents use hyperref names such as page.1 and section*.1.
        destinations = reader.named_destinations
        for page in reader.pages:
            for link in page.get("/Annots", []):
                action = link.get_object()["/A"]
                if isinstance(action.get("/D"), str):
                    action[NameObject("/D")] = destinations[action["/D"]].dest_array

        writer.append(reader, outline_item=title)
        writer.set_page_label(start, len(writer.pages) - 1, style="/D", prefix=prefix, start=1)

    writer.page_mode = "/UseOutlines"
    writer.write(root / "ramsey-with-supplement.pdf")


if __name__ == "__main__":
    combine()
