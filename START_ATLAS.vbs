Option Explicit
Dim sh, fso, folder, cmd
Set sh = CreateObject("WScript.Shell")
Set fso = CreateObject("Scripting.FileSystemObject")
folder = fso.GetParentFolderName(WScript.ScriptFullName)
sh.CurrentDirectory = folder
cmd = "pyw -3 """ & folder & "\atlas_studio.py"""
sh.Run cmd, 0, False
