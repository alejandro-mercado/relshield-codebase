"""Expose the query package."""

from .index import FactIndex
from .rangeplan import Stats, holds

__all__ = ["FactIndex", "Stats", "holds"]
