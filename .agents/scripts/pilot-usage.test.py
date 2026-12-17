import json
import runpy
import unittest
from pathlib import Path


summarize = runpy.run_path(str(Path(__file__).with_name("pilot-usage.py")))["summarize"]


class PilotUsage(unittest.TestCase):
    def test_conventions_do_not_depend_on_provider(self):
        for output in (0, 17, 2**53 + 1, None):
            for cached in (0, 29, None):
                row = json.dumps({"output_tokens": output, "cache_read_tokens": cached})
                other = '{"output_tokens":3,"cache_read_tokens":1}'
                result = summarize([row, other])
                self.assertEqual(result, summarize([other, row]))
                self.assertEqual(result["calls"], 2)
                self.assertEqual(result["output_tokens"], None if output is None else output + 3)
                self.assertEqual(result["cache_read_tokens"], None if cached is None else cached + 1)
                expected = None if None in (output, cached) else output + cached + 4
                self.assertEqual(result["tokens"], expected)

    def test_invalid_input_cannot_produce_a_partial_total(self):
        with self.assertRaises(ValueError):
            summarize([" "])
        good = '{"output_tokens":1,"cache_read_tokens":2}'
        for bad in ("{}", "[]", "invalid", '{"total_tokens":1}', '{"output_tokens":1}'):
            with self.assertRaises(ValueError):
                summarize([good, bad])
        for bad in (-1, 1.2, True, "1"):
            with self.assertRaises(ValueError):
                summarize([good, json.dumps({"output_tokens": bad, "cache_read_tokens": None})])


if __name__ == "__main__":
    unittest.main()
