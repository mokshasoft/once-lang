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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z32.AbstractToX86Z45Z32 where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.SigOpCall
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax
import qualified MAlonzo.Code.Once.Float.Word
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Float.Dyadic
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Once.Target.SymbolFresh
import qualified MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg
import qualified MAlonzo.Code.Once.Type

-- Once.CCC.Target.X86-32.AbstractToX86-32.IntW.fromℤ
d_fromℤ_12 :: Integer -> Integer
d_fromℤ_12
  = coe MAlonzo.Code.Once.Spec.Word.d_fromℤ_22 (coe (32 :: Integer))
-- Once.CCC.Target.X86-32.AbstractToX86-32.IntW.modulus
d_modulus_14 :: Integer
d_modulus_14
  = coe
      MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer))
-- Once.CCC.Target.X86-32.AbstractToX86-32.slot-to-disp
d_slot'45'to'45'disp_16 :: Integer -> Integer
d_slot'45'to'45'disp_16 v0
  = coe
      mulInt (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slot'45'size_124)
-- Once.CCC.Target.X86-32.AbstractToX86-32.room-code
d_room'45'code_20 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_room'45'code_20 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
               (coe (1 :: Integer))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe
                     MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                     (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                     (addInt
                        (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                           (coe v0))))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd_102)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
                     (coe
                        MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'1_104)
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                              (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                              (coe (1 :: Integer))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.fits-or-out
d_fits'45'or'45'out_24 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_fits'45'or'45'out_24 v0 v1
  = if coe v0
      then coe v1
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.CCC.Target.X86-32.AbstractToX86-32.room-fits?
d_room'45'fits'63'_28 :: Integer -> Bool
d_room'45'fits'63'_28 v0
  = coe
      ltInt
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126 (coe v0))
      (coe
         MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
-- Once.CCC.Target.X86-32.AbstractToX86-32.out-code
d_out'45'code_32 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_out'45'code_32
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Target.X86-32.AbstractToX86-32.part
d_part_34 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_part_34 v0 v1 = if coe v0 then coe v1 else coe d_out'45'code_32
-- Once.CCC.Target.X86-32.AbstractToX86-32.heap-room
d_heap'45'room_38 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_heap'45'room_38 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                  (coe
                     MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                  (coe (0 :: Integer)))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe (1 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                     (coe
                        MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                        (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                        (addInt
                           (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                              (coe v0))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd_102)
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'1_104)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.stack-room
d_stack'45'room_42 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_stack'45'room_42 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe (1 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                     (coe
                        MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                        (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                        (addInt
                           (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                              (coe v0))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd_102)
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'1_104)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.heap-code
d_heap'45'code_46 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_heap'45'code_46 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             d_part_34 (coe d_room'45'fits'63'_28 (coe v0))
             (coe d_heap'45'room_38 (coe v0))
-- Once.CCC.Target.X86-32.AbstractToX86-32.stack-code
d_stack'45'code_50 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_stack'45'code_50 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             d_part_34 (coe d_room'45'fits'63'_28 (coe v0))
             (coe d_stack'45'room_42 (coe v0))
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-slow
d_lower'45'slow_54 ::
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'slow_54 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         d_fits'45'or'45'out_24 (coe v0)
         (coe d_room'45'code_20 (coe addInt (coe v1) (coe v2))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                     (coe v2))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                        (coe (0 :: Integer))))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'2_114)
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.push-room
d_push'45'room_62 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_push'45'room_62
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jb'45'fwd2_108)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'2_114)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.top-code
d_top'45'code_64 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_top'45'code_64 v0
  = coe
      d_part_34 (coe d_room'45'fits'63'_28 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                     (coe (1 :: Integer))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                        (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                        (coe
                           MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                           (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                           (addInt
                              (coe (1 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                                 (coe v0))))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd_102)
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
                           (coe
                              MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'1_104)
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.fits-code
d_fits'45'code_68 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_fits'45'code_68
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd_102)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'1_104)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-room-c
d_lower'45'room'45'c_70 ::
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'room'45'c_70 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe (1 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                     (coe
                        MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                        (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                        (addInt
                           (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                              (coe v2))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd2_106)
                  (coe d_lower'45'slow_54 (coe v0) (coe v1) (coe v2))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-room
d_lower'45'room_78 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'room_78 v0 v1
  = coe
      d_lower'45'room'45'c_70
      (coe d_room'45'fits'63'_28 (coe addInt (coe v0) (coe v1))) (coe v0)
      (coe v1)
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-out
d_lower'45'out_84 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'out_84
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                     (coe
                        MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                     (coe (0 :: Integer))))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-pick
d_lower'45'pick_86 ::
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'pick_86 v0 v1 v2
  = if coe v0
      then coe d_lower'45'room_78 (coe v1) (coe v2)
      else coe d_lower'45'out_84
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-code
d_lower'45'code_96 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'code_96 v0 v1
  = coe
      d_lower'45'pick_86 (coe d_room'45'fits'63'_28 (coe v1)) (coe v0)
      (coe v1)
-- Once.CCC.Target.X86-32.AbstractToX86-32.room-code′
d_room'45'code'8242'_102 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_room'45'code'8242'_102 v0 v1
  = case coe v1 of
      0 -> coe d_heap'45'code_46 (coe v0)
      _ -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_lower'45'code_96 (coe v0) (coe v1))
             (coe d_heap'45'code_46 (coe v0))
-- Once.CCC.Target.X86-32.AbstractToX86-32.start-tail
d_start'45'tail_110 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_start'45'tail_110 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
               (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                     (coe v1))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                        (coe (0 :: Integer))))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.reg-for
d_reg'45'for_116 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
d_reg'45'for_116 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
        -> coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ecx_14
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
        -> coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v1
        -> coe
             MAlonzo.Code.Once.Target.GpOrder.du_at_90
             MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.d_gp'45'order_36 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.ext-move
d_ext'45'move_120 ::
  Bool -> [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_ext'45'move_120 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      else coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
-- Once.CCC.Target.X86-32.AbstractToX86-32.SigOpLower.sigop-code
d_sigop'45'code_124 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_sigop'45'code_124 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_sigop'45'code_26
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92)
      (coe d_ext'45'move_120) v3 v4 v5
-- Once.CCC.Target.X86-32.AbstractToX86-32.SigOpLower.sigop-code-ext
d_sigop'45'code'45'ext_126 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_126 = erased
-- Once.CCC.Target.X86-32.AbstractToX86-32.SigOpLower.sigop-code-int
d_sigop'45'code'45'int_128 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_128 = erased
-- Once.CCC.Target.X86-32.AbstractToX86-32.sigop-code
d_sigop'45'code_136 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_sigop'45'code_136 ~v0 ~v1 ~v2 = du_sigop'45'code_136
du_sigop'45'code_136 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
du_sigop'45'code_136
  = coe
      MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_sigop'45'code_26
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92)
      (coe d_ext'45'move_120)
-- Once.CCC.Target.X86-32.AbstractToX86-32.sigop-code-int
d_sigop'45'code'45'int_148 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_148 = erased
-- Once.CCC.Target.X86-32.AbstractToX86-32.sigop-code-ext
d_sigop'45'code'45'ext_160 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_160 = erased
-- Once.CCC.Target.X86-32.AbstractToX86-32.place-of
d_place'45'of_162 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3732 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34
d_place'45'of_162 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3734 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)
                (coe d_slot'45'to'45'disp_16 (coe v1)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                (coe d_reg'45'for_116 (coe v1))
                (coe d_slot'45'to'45'disp_16 (coe v2)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                (coe d_slot'45'to'45'disp_16 (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.ropnd-of
d_ropnd'45'of_172 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34
d_ropnd'45'of_172 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
             (coe d_reg'45'for_116 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v1 v2
        -> coe
             d_place'45'of_162
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 (coe v1)
                (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.spAdj
d_spAdj_182 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_spAdj_182 v0 v1
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.CCC.Target.X86-32.AbstractToX86-32.compile-abstract
d_compile'45'abstract_190 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_compile'45'abstract_190 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v1 v2
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3742 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_116 (coe v2)))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_116 (coe v3))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3744 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_116 (coe v2)))
                       (coe d_place'45'of_162 (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3746 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_lea_46
                       (coe d_reg'45'for_116 (coe v2))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)
                          (coe d_slot'45'to'45'disp_16 (coe v3))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3748 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_lea_46
                       (coe d_reg'45'for_116 (coe v2))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                          (coe d_reg'45'for_116 (coe v3))
                          (coe d_slot'45'to'45'disp_16 (coe v4))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3750 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_116 (coe v2)))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3756 v3 v4 v5
               -> case coe v4 of
                    MAlonzo.Code.Once.Type.C_fits'45'int_26
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe d_reg'45'for_116 (coe v2)))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                 (coe
                                    MAlonzo.Code.Once.Spec.Word.d_fromℤ_22 (coe (32 :: Integer))
                                    (coe v5))))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.Type.C_fits'45'float_28
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe d_reg'45'for_116 (coe v2)))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                 (coe
                                    MAlonzo.Code.Once.Float.Word.d_round_58
                                    (coe MAlonzo.Code.Once.Spec.Float.Dyadic.d_binary32_50)
                                    (coe v5))))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3758 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov'45'code_118
                       (coe d_reg'45'for_116 (coe v2)) (coe v3))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                (coe d_place'45'of_162 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe d_reg'45'for_116 (coe v1))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3766
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call_90
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slot'45'size_124))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v1 v2 v3
        -> coe
             du_sigop'45'code_136
             (coe
                MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
                (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_block'45'answer_10
                (coe MAlonzo.Code.Once.SigOp.Info.d_conB_122 (coe v3)))
             (MAlonzo.Code.Once.Target.Symbol.d_once'45'symbol'45'path_74
                (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3774
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ecx_14)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3776 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe d_reg'45'for_116 (coe v1)))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                         (coe v2))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3778 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_898
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                          (coe (1 :: Integer))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sbb_56
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                (coe (1 :: Integer))))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_900
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_test_80
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_setcc_74
                          (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'e_22)
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_movzb_76
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'dead_902 v2
               -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'bit_904 v2
               -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v2 v3 v4 v5 v6
               -> coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop.du_rsigop'45'x86'45'32_128
                    (coe v4)
                    (coe
                       MAlonzo.Code.Data.List.Base.du_map_22 (coe d_ropnd'45'of_172)
                       (coe v5))
                    (coe d_reg'45'for_116 (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_label_116
                       (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jmp'45'l_120
                       (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base_12
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ecx_14)))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                          (coe (0 :: Integer))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_je_88
                          (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v2 v3 v4
               -> case coe v2 of
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_888 v5
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_test_80
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                        (coe d_reg'45'for_116 (coe v5)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                        (coe d_reg'45'for_116 (coe v5))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_je_88
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_test_80
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                        (coe d_reg'45'for_116 (coe v5)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                        (coe d_reg'45'for_116 (coe v5))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jne_84
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_890 v5 v6 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe d_reg'45'for_116 (coe v6)))
                              (coe d_ropnd'45'of_172 (coe v7)))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jcc_86
                                 (coe
                                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop.d_ccOf_96
                                    (coe v5) (coe v3))
                                 (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'zf_892 v5
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jne_84
                                     (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_je_88
                                     (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'mem_894 v5 v6
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                                     (coe
                                        d_place'45'of_162
                                        (coe
                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736
                                           (coe v5) (coe v6)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                        (coe (0 :: Integer))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_je_88
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_78
                                     (coe
                                        d_place'45'of_162
                                        (coe
                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736
                                           (coe v5) (coe v6)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                        (coe (0 :: Integer))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jne_84
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_label_116
                       (coe MAlonzo.Code.Once.CCC.Label.C_callee_34 (coe v2)))
                    (coe
                       d_spAdj_182
                       (coe
                          (\ v4 ->
                             coe
                               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
                               (coe
                                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24))
                               (coe
                                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 (coe v4))))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                          (coe v3)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v2
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       d_spAdj_182
                       (coe
                          (\ v3 ->
                             coe
                               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                               (coe
                                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24))
                               (coe
                                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 (coe v3))))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                          (coe v2)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_ret_96)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'l_94
                       (coe
                          MAlonzo.Code.Once.CCC.Label.C_callee_34
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v2 v3
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       d_fits'45'or'45'out_24
                       (coe d_room'45'fits'63'_28 (coe addInt (coe v2) (coe v3)))
                       (coe d_room'45'code_20 (coe addInt (coe v2) (coe v3))))
                    (coe d_start'45'tail_110 (coe v2) (coe v3))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_92
                       (coe
                          MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'leave'45'symbol_164))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v2
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe d_push'45'room_62)
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_push_48
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe d_reg'45'for_116 (coe v2))))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_pop_50
                       (coe d_reg'45'for_116 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                       (coe
                          d_place'45'of_162
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 (coe v2)
                             (coe v3))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_test_80
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_je'45'fwd3_110)
                          (coe
                             MAlonzo.Code.Data.List.Base.du__'43''43'__32
                             (coe d_push'45'room_62)
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_push_48
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'3_112)
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_push_48
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_116 (coe v2))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'l_94
                       (coe
                          MAlonzo.Code.Once.CCC.Label.C_callee_34
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3782 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v1
        -> coe
             d_room'45'code'8242'_102
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_3726 (coe v1))
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_3728 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3786 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v1
        -> let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v3 v4
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe d_top'45'code_64 (coe v4))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                (coe d_reg'45'for_116 (coe v3)))
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_126
                                      (coe v4))))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
                  -> coe d_fits'45'code_68
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v3
                  -> coe d_top'45'code_64 (coe v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v3 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                          (coe
                             d_place'45'of_162
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v4))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                             (coe
                                d_place'45'of_162
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 (coe v3)
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3790)))
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v3 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                          (coe
                             d_place'45'of_162
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 (coe v3)
                                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3790))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                             (coe
                                d_place'45'of_162
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v4)))
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                _ -> coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.compile-trace-cnt
d_compile'45'trace'45'cnt_336 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_compile'45'trace'45'cnt_336 ~v0 v1 v2
  = du_compile'45'trace'45'cnt_336 v1 v2
du_compile'45'trace'45'cnt_336 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_compile'45'trace'45'cnt_336 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_compile'45'trace'45'cnt_336 (coe v0) (coe v3)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_compile'45'abstract_190 (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_compile'45'trace'45'cnt_336 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.compile-trace
d_compile'45'trace_354 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_compile'45'trace_354 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_compile'45'abstract_190 (coe v1))
             (coe d_compile'45'trace_354 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.compile-trace-cnt-agrees
d_compile'45'trace'45'cnt'45'agrees_366 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_compile'45'trace'45'cnt'45'agrees_366 = erased
