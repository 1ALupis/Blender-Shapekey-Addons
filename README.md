<div align="center">

<img src="https://lupis.live/assets/images/BSA_LogoWide.jpg" width="100%" height="100%">

<div align="left">



**Blender Shapekey Add-Ons** is a comprehensive toolset for managing, organizing, and editing shapekeys directly inside Blender.  
It streamlines complex workflows with features for creation, duplication, sorting, grouping, and batch editing, making it an essential workflow booster for modelers, riggers, and character artists.


## Features
### Core Management
- **Create and Duplicate Keys:** Create new shapekeys from scratch, combine selected ones, or duplicate existing keys with prefix and suffix options.  
- **Safe Deletion:** Remove multiple shapekeys at once with confirmation and a selection count.

### Navigation and Selection
- **Scrollable Shapekey List:** Quickly navigate even the largest shapekey stacks.
- **Search & Filter:** Instantly locate shapekeys by name or group tag.
- **Selection Tools:** Select all, none, or invert - only affects visible (filtered) keys.
- **Range Selection:** Hold **Shift** to select between two shapekeys.

### Organization and Editing
- **Grouping System:** Tag shapekeys with custom group names for easy filtering.
- **Rename Suite:** Add prefixes/suffixes, find & replace, or auto-number shapekeys.
- **Batch Editing:** Adjust slider ranges, reset values, and toggle mute for many keys at once.
- **Shapekey Sync:** Continuously copy matching shapekey values and slider ranges to sibling meshes under the same parent.
- **Shapekey Transfer (EXPERIMENTAL):** Transfer selected shapekeys to another mesh using one of several matching methods:
  - **Names Only:** Create empty target shapekeys from selected source names without transferring vertex data; existing names are skipped.
  - **Match Topology:** Copy vertex positions directly when both meshes have matching topology.
  - **Nearest Vertex:** Transfer deformation using the nearest source vertex in world space.
  - **Nearest Barycentric:** Project onto the source surface and interpolate deformation across the nearest triangle.
  - **Raycast:** Project along target vertex normals and interpolate deformation at the hit surface point.
- **Apply Modifiers with Shape Keys:** Choose modifiers from a checklist and apply them while rebuilding the mesh's shape keys.
- **Safe Ordering:** Move keys around without ever pushing them above the Basis.
- **Collapsible UI Sections:** Clean and organized interface for Groups, Rename, and Batch Edits.

### Update System
- **Built-in Update Checker:** Check for new releases from within Blender, either manually or automatically at startup.  
- Displays the current installed version and links directly to the GitHub releases page.
- **Download & Install** the latest update directly from inside Blender without needing to manually grab the files.


## Installation
1. Download the latest release from the [Releases](https://github.com/1ALupis/Blender-Shapekey-Addons/releases) page.  
2. In Blender, go to **Edit → Preferences → Add-ons → Install from Disk...**  
3. Select the downloaded `.zip` file.  
4. Enable **Blender Shapekey Add-Ons** from the list.


## Location in Blender
- **Panel:** `Object Data Properties → Shape Keys → Blender Shapekey Add-Ons`


## Usage Tips
- Enter a search term in **Find** to automatically select all shapekeys that match (case-insensitive).
- Use **Groups** to categorize shapekeys by function or facial region.
- The **Batch Edits** section allows global edits to slider limits, mute state, and value resets.


## License
This add-on is licensed under the **GNU General Public License v3 (GPLv3)**.
It is free and open-source. You may modify and redistribute it under the same license.
See [LICENSE](LICENSE) for the full license text.

The **Apply Modifiers with Shape Keys** feature is adapted from [CGCookie's Apply Modifiers with Shape Keys](https://github.com/CGCookie/apply_modifiers_with_shape_keys), created by Wayne Dixon and also licensed under GPL-3.0-or-later. The adaptation retains attribution in the source code.


## Issues & Contributions
Found a bug or want to contribute?  
Visit the issue tracker: [GitHub Issues](https://github.com/1ALupis/Blender-Shapekey-Addons/issues)

---

© 2026 **1ALupis** — *Blender Shapekey Add-Ons*
</div>
