{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.CCC.Codegen.ImageSymbols where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Once.Target.SymbolFresh

-- Once.CCC.Codegen.ImageSymbols.entry-symbol
d_entry'45'symbol_8 :: MAlonzo.Code.Agda.Builtin.String.T_String_6
d_entry'45'symbol_8 = coe ("once_main" :: Data.Text.Text)
-- Once.CCC.Codegen.ImageSymbols.ctrl-defs
d_ctrl'45'defs_10 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3668 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_ctrl'45'defs_10 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_callee_34 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.ctrl-refs
d_ctrl'45'refs_16 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3668 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_ctrl'45'refs_16 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe
                   MAlonzo.Code.Once.CCC.Label.C_callee_34
                   (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'leave'45'symbol_164)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe
                   MAlonzo.Code.Once.CCC.Label.C_callee_34
                   (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.instr-defs
d_instr'45'defs_28 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_instr'45'defs_28 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v2
           -> coe d_ctrl'45'defs_10 (coe v2)
         _ -> coe v1)
-- Once.CCC.Codegen.ImageSymbols.part-refs
d_part'45'refs_32 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_part'45'refs_32 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Codegen.ImageSymbols.stack-refs
d_stack'45'refs_34 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_stack'45'refs_34 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Codegen.ImageSymbols.place-refs
d_place'45'refs_36 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3732 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_place'45'refs_36 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3734 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.src-refs
d_src'45'refs_38 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3740 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_src'45'refs_38 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3742 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3744 v1
        -> coe d_place'45'refs_36 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3746 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3748 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3750 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3756 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3758 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Once.CCC.Label.d_thunkSym_188 (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.list-refs
d_list'45'refs_44 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_list'45'refs_44 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v1 v2
        -> coe
             d_place'45'refs_36
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v1 v2
        -> coe
             d_place'45'refs_36
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.instr-refs
d_instr'45'refs_50 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_instr'45'refs_50 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v2 v3
           -> coe d_src'45'refs_38 (coe v2)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v2 v3
           -> coe d_place'45'refs_36 (coe v3)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v2 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.Symbol.d_once'45'symbol'45'path_74
                   (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v4)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v2
           -> coe d_ctrl'45'refs_16 (coe v2)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v2
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   d_stack'45'refs_34
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_3728 (coe v2)))
                (coe
                   d_part'45'refs_32
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_3726 (coe v2)))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
           -> coe d_list'45'refs_44 (coe v2)
         _ -> coe v1)
-- Once.CCC.Codegen.ImageSymbols.adefs
d_adefs_64 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_adefs_64 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_instr'45'defs_28 (coe v1)) (coe d_adefs_64 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.arefs
d_arefs_70 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_arefs_70 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_instr'45'refs_50 (coe v1)) (coe d_arefs_70 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
